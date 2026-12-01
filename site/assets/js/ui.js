/**
 * Shared portal UI behaviors:
 * - Responsive single-tree navigation (Popover on narrow, inline on wide)
 * - Accessible copy-to-clipboard buttons using Invoker Commands + click fallback
 * - Dynamic range-slider progress variable for browsers without `accent-color`
 */

// Conditionally load Popover polyfill only when native support is missing
if (!Object.hasOwn(HTMLElement.prototype, "popover")) {
  import("https://unpkg.com/@oddbird/popover-polyfill@latest/dist/popover.min.js").catch(() => {});
}

// 1. Responsive Site Navigation
function initNavbar() {
  const header = document.querySelector(".site-header");
  const inner = header?.querySelector(".header-inner");
  const menu = document.getElementById("site-menu");
  if (!header || !inner || !menu) return;

  let lastWidth = 0;

  function updateLayout() {
    const width = header.clientWidth;
    const isWide = header.classList.contains("is-wide");
    if (!isWide && width <= lastWidth && lastWidth > 0) return;
    lastWidth = width;

    const wasOpen = !isWide && menu.matches(":popover-open");
    header.classList.add("is-measuring", "is-wide");
    menu.removeAttribute("popover");

    const fits = inner.scrollWidth <= inner.clientWidth + 1;
    if (!fits) {
      header.classList.remove("is-wide");
      menu.setAttribute("popover", "auto");
      if (wasOpen && typeof menu.showPopover === "function") {
        try {
          menu.showPopover();
        } catch {
          // ignore if polyfill not yet ready
        }
      }
    }

    requestAnimationFrame(() => header.classList.remove("is-measuring"));
  }

  const ro = new ResizeObserver(updateLayout);
  ro.observe(header);
  ro.observe(menu);
  updateLayout();
}

// 2. Copy Buttons (Invoker Commands + Fallback + VoiceOver dedup)
const copyTimers = new WeakMap();
let lastAnnouncement = "";

function reportCopy(button, ok) {
  const tip = button.nextElementSibling;
  if (!tip) return;
  clearTimeout(copyTimers.get(button));
  button.removeAttribute("data-copied");
  button.removeAttribute("data-failed");

  let message = ok ? "Copied" : "Copy failed";
  if (message === lastAnnouncement) message += "\u00A0";
  lastAnnouncement = message;

  tip.textContent = "";
  void button.offsetWidth;
  button.setAttribute(ok ? "data-copied" : "data-failed", "");
  requestAnimationFrame(() => {
    tip.textContent = message;
  });

  copyTimers.set(
    button,
    setTimeout(() => {
      button.removeAttribute("data-copied");
      button.removeAttribute("data-failed");
      tip.textContent = "";
    }, 2000)
  );
}

async function copyTarget(button, target) {
  const text = target.matches("input, textarea") ? target.value : target.innerText.trim();
  if (!text) return;
  try {
    await navigator.clipboard.writeText(text);
    reportCopy(button, true);
  } catch {
    reportCopy(button, false);
  }
}

function initCopyButtons() {
  if ("CommandEvent" in window) {
    document.addEventListener(
      "command",
      (event) => {
        if (event.command === "--copy" && event.source && event.target) {
          copyTarget(event.source, event.target);
        }
      },
      true
    );
  } else {
    document.addEventListener("click", (event) => {
      if (event.defaultPrevented) return;
      const button = event.target.closest('button[command="--copy"]');
      if (!button) return;
      const targetId = button.getAttribute("commandfor");
      const target = targetId ? document.getElementById(targetId) : null;
      if (target) copyTarget(button, target);
    });
  }
}

// 3. Range slider fallback for browsers lacking accent-color
function initRangeFallback() {
  if (CSS.supports("accent-color", "auto")) return;
  const sync = (el) => {
    const min = parseFloat(el.min || "0");
    const max = parseFloat(el.max || "100");
    const val = parseFloat(el.value || "0");
    const pct = max > min ? ((val - min) / (max - min)) * 100 : 0;
    el.style.setProperty("--progress", `${pct}%`);
  };
  for (const slider of document.querySelectorAll('input[type="range"]')) {
    sync(slider);
    slider.addEventListener("input", () => sync(slider));
  }
}

// 4. Math typesetting via KaTeX auto-render (with time-scales macros)
function initMath() {
  if (typeof window.renderMathInElement !== "function") return;
  window.renderMathInElement(document.body, {
    delimiters: [
      { left: "$$", right: "$$", display: true },
      { left: "\\[", right: "\\]", display: true },
      { left: "$", right: "$", display: false },
      { left: "\\(", right: "\\)", display: false },
    ],
    macros: {
      "\\icirc": "\\overset{\\odot}{\\imath}",
      "\\T": "\\mathbb{T}",
      "\\R": "\\mathbb{R}",
      "\\C": "\\mathbb{C}",
      "\\Z": "\\mathbb{Z}",
      "\\N": "\\mathbb{N}",
      "\\boxp": "\\boxplus_{\\mathbb{T}}",
      "\\boxm": "\\boxminus_{\\mathbb{T}}",
    },
    throwOnError: false,
  });
}

document.addEventListener("DOMContentLoaded", () => {
  initNavbar();
  initCopyButtons();
  initRangeFallback();
  initMath();
});
