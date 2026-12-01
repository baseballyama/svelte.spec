import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.events.on.remove"],
	description: "The function returned by on removes the listener; calling it again has no effect (client only: uses DOM events)",
	modes: ["client"],
	kind: "runtime",
	test({ module, assert, window }) {
		const target = new window.EventTarget();
		let calls = 0;
		const off = module.on(target, 'x', () => calls++);
		target.dispatchEvent(new window.Event('x'));
		off();
		target.dispatchEvent(new window.Event('x'));
		off();
		target.dispatchEvent(new window.Event('x'));
		assert.equal(calls, 1);
		// a capture listener is removed too (the options are passed to removeEventListener)
		const offCapture = module.on(target, 'y', () => calls++, { capture: true });
		target.dispatchEvent(new window.Event('y'));
		offCapture();
		target.dispatchEvent(new window.Event('y'));
		assert.equal(calls, 2);
	},
});
