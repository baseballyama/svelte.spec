import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.events.on.options"],
	description: "The options of on have their DOM meaning: once, passive and signal (client only: uses DOM events)",
	modes: ["client"],
	kind: "runtime",
	test({ module, assert, window }) {
		const target = new window.EventTarget();
		let once = 0;
		module.on(target, 'a', () => once++, { once: true });
		target.dispatchEvent(new window.Event('a'));
		target.dispatchEvent(new window.Event('a'));
		assert.equal(once, 1);

		let prevented;
		module.on(
			target,
			'b',
			(e) => {
				e.preventDefault();
				prevented = e.defaultPrevented;
			},
			{ passive: true }
		);
		target.dispatchEvent(new window.Event('b', { cancelable: true }));
		assert.equal(prevented, false);

		const controller = new window.AbortController();
		let signalled = 0;
		module.on(target, 'c', () => signalled++, { signal: controller.signal });
		target.dispatchEvent(new window.Event('c'));
		controller.abort();
		target.dispatchEvent(new window.Event('c'));
		assert.equal(signalled, 1);
	},
});
