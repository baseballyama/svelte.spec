// Host stub: jsdom does not implement window.matchMedia. A list's `matches` is read from
// window.__specMedia.matches[query] (default false); window.__specMedia.set(query, value) changes it
// and dispatches a `change` event on the lists created for that query. window.__specMedia.lists
// holds every list created, in order, so tests can inspect the query strings.
// The protocol is shared with the stub of tests/suite/21-stdlib-motion, so either may install it.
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
