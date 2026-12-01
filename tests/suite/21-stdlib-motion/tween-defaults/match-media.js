// Host stub: the jsdom window of the harness does not implement window.matchMedia, which
// svelte/motion needs when it is evaluated (prefersReducedMotion is a MediaQuery). The stub is
// identical in every test of this area: the `matches` of a list is read from
// window.__specMedia.matches[query] (default false), and window.__specMedia.set(query, value)
// changes it and dispatches a `change` event on the lists created for that query.
if (typeof window !== 'undefined' && typeof window.matchMedia !== 'function') {
	const state = { matches: Object.create(null), lists: [] };
	state.set = (query, value) => {
		state.matches[query] = value;
		for (const list of state.lists) {
			if (list.media === query) list.dispatchEvent(new window.Event('change'));
		}
	};
	window.__specMedia = state;
	window.matchMedia = (media) => {
		const list = new window.EventTarget();
		Object.defineProperty(list, 'media', { value: media });
		Object.defineProperty(list, 'matches', { get: () => state.matches[media] ?? false });
		state.lists.push(list);
		return list;
	};
}
