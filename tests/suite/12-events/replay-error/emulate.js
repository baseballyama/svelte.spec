// Emulates what a browser does with server-rendered HTML before the component is
// hydrated: inline event handler content attributes (on*) of the elements in the
// target are active, inline scripts in the target have run, and then the given
// events are fired on the matching elements. The DOM used by the suite does none of
// this by itself. The emulation does not depend on how an implementation records
// the events.

/**
 * @param {Array<[string, string]>} events pairs of [selector, event type], fired in order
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
		if (el.nodeName === 'SCRIPT' && !(/** @type {any} */ (el).type)) {
			new Function(el.textContent ?? '')();
		}
	}
	for (const [selector, type] of events) {
		for (const el of target.querySelectorAll(selector)) {
			el.dispatchEvent(new Event(type));
		}
	}
}
