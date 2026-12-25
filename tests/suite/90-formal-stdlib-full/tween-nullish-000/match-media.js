// Host stub: the jsdom window of the harness does not implement window.matchMedia, which
// svelte/motion needs when it is evaluated (prefersReducedMotion is a MediaQuery). Every list
// created by the stub does not match.
if (typeof window !== 'undefined' && typeof window.matchMedia !== 'function') {
	window.matchMedia = (media) => {
		const list = new window.EventTarget();
		Object.defineProperty(list, 'media', { value: media });
		Object.defineProperty(list, 'matches', { value: false });
		return list;
	};
}
