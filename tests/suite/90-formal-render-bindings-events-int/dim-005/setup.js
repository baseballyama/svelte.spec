// jsdom has no ResizeObserver. Install a minimal mock (once per realm) that records the
// observed elements and the options, so that the test can deliver entries itself.
if (typeof window !== 'undefined' && typeof globalThis.ResizeObserver === 'undefined') {
	globalThis.__spec_resize_observers = [];
	globalThis.ResizeObserver = class ResizeObserver {
		constructor(callback) {
			this.callback = callback;
			this.targets = new Map();
			globalThis.__spec_resize_observers.push(this);
		}
		observe(element, options) {
			this.targets.set(element, options);
		}
		unobserve(element) {
			this.targets.delete(element);
		}
		disconnect() {
			this.targets.clear();
		}
	};
}
