import { defineTest } from '#harness';

const delegated = ["beforeinput","click","change","dblclick","contextmenu","focusin","focusout","input","keydown","keyup","mousedown","mousemove","mouseout","mouseover","mouseup","pointerdown","pointermove","pointerout","pointerover","pointerup","touchend","touchmove","touchstart"];
const not_delegated = ["focus","blur","mouseenter","mouseleave","submit","keypress","wheel","scroll","pointerenter","pointerleave","pointercancel","touchcancel","load","toggle","dragstart","drop","copy","paste","reset","select","animationend","transitionend","gotpointercapture"];

export default defineTest({
	spec: ['event.attach.delegated', 'event.attach.direct', 'event.delegate.after-native'],
	description:
		'Exactly the delegated event types are delegated: for them a native bubble listener of the parent runs before the event attribute of the child; for other types (a sample of common ones) the attribute, a listener on the element itself, runs first',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs, window }) {
		const parent = target.querySelector('#parent');
		const span = target.querySelector('span');
		const native = (e) => console.log(e.type + ' native');
		// pointer, touch and wheel listeners may be added at the next microtask checkpoint
		await Promise.resolve();
		for (const type of [...delegated, ...not_delegated]) parent.addEventListener(type, native);
		try {
			for (const type of delegated) {
				logs.length = 0;
				span.dispatchEvent(new window.Event(type, { bubbles: true }));
				assert.deepEqual(logs, [type + ' native', type + ' attribute'], type);
			}
			for (const type of not_delegated) {
				logs.length = 0;
				span.dispatchEvent(new window.Event(type, { bubbles: true }));
				assert.deepEqual(logs, [type + ' attribute', type + ' native'], type);
			}
		} finally {
			for (const type of [...delegated, ...not_delegated]) parent.removeEventListener(type, native);
		}
	}
});
