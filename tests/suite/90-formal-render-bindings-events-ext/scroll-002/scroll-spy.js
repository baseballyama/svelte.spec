// Replaces `scrollTo` and `scroll` on both the global object and `window` (in the conformance
// environment they are different objects) with spies that log `scrollTo <x> <y>`. Returns a
// function that restores the originals.
export function spy_scroll() {
	const targets = [...new Set([globalThis, globalThis.window].filter(Boolean))];
	const restore = [];
	for (const target of targets) {
		for (const name of ['scrollTo', 'scroll']) {
			const own = Object.getOwnPropertyDescriptor(target, name);
			target[name] = (a, b) => {
				const w = globalThis.window;
				const [x, y] = a !== null && typeof a === 'object' ? [a.left ?? w.scrollX, a.top ?? w.scrollY] : [a, b];
				console.log('scrollTo ' + x + ' ' + y);
			};
			restore.push(() => {
				if (own) Object.defineProperty(target, name, own);
				else delete target[name];
			});
		}
	}
	return () => restore.forEach((f) => f());
}

// In a browser, `addEventListener` and `removeEventListener` are globals (inherited by the global
// object); the conformance environment exposes only the own properties of the jsdom window.
if (typeof globalThis.addEventListener !== 'function') {
	globalThis.addEventListener = (...args) => window.addEventListener(...args);
	globalThis.removeEventListener = (...args) => window.removeEventListener(...args);
}
