// Emulates what a browser does with server-rendered HTML before the component is hydrated:
// inline event handler content attributes (on*) of the elements in the target are active, and
// then the given events are fired on the matching elements, each event object carrying an id.
// The DOM used by the suite does none of this by itself. The emulation does not depend on how an
// implementation records the events.
//
// `error` events do not bubble, but they reach the window in the capture phase, where the test
// harness reports every `error` event as an uncaught error. While an event is dispatched on an
// element, `in_shadow` keeps the element connected but inside a shadow tree: an event that is not
// composed stops at the shadow root, so it reaches the element's own listeners and nothing else.

/** Moves an element into the shadow root of a new host in the body; returns the function that
 *  puts it back where it was. */
export function in_shadow(el) {
	const parent = el.parentNode;
	const next = el.nextSibling;
	const host = document.createElement('div');
	document.body.append(host);
	host.attachShadow({ mode: 'open' }).append(el);
	return () => {
		if (el.parentNode === host.shadowRoot) parent.insertBefore(el, next);
		host.remove();
	};
}

/**
 * @param {Array<[string, string, number]>} events [selector, event type, id], fired in order
 */
export function emulate_browser(events) {
	if (typeof document === 'undefined') return;
	const target = document.querySelector('main');
	if (!target) return;
	for (const el of target.querySelectorAll('*')) {
		for (const attr of Array.from(el.attributes)) {
			if (attr.name.startsWith('on') && attr.name.length > 2) {
				/** @type {any} */ (el)[attr.name] = new Function('event', attr.value);
			}
		}
	}
	for (const [selector, type, id] of events) {
		for (const el of target.querySelectorAll(selector)) {
			const restore = in_shadow(el);
			try {
				el.dispatchEvent(Object.assign(new Event(type), { __id: id }));
			} finally {
				restore();
			}
		}
	}
}
