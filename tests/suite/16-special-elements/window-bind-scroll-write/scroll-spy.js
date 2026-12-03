// Replaces `scrollTo` and `scroll` on both the global object and `window` (in the conformance
// environment they are different objects) with spies that log `scrollTo <x> <y>`, so that an
// implementation is observed whichever of them it calls, with positional arguments or with a
// `ScrollToOptions` object. Returns a function that restores the originals.
export function spy_scroll() {
	const targets = [...new Set([globalThis, globalThis.window].filter(Boolean))];
	/** @type {Array<() => void>} */
	const restore = [];
	for (const target of targets) {
		for (const name of ['scrollTo', 'scroll']) {
			const own = Object.getOwnPropertyDescriptor(target, name);
			target[name] = (a, b) => {
				const w = globalThis.window;
				const [x, y] =
					a !== null && typeof a === 'object'
						? [a.left ?? w.scrollX, a.top ?? w.scrollY]
						: [a, b];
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
