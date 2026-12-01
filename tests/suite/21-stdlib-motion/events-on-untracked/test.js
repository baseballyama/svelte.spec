import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.events.on.untracked"],
	description: "The handler of on runs without an active reaction: signals it reads do not become dependencies of an effect that dispatches the event synchronously (client only: uses DOM events)",
	modes: ["client"],
	kind: "runtime",
	test({ module, assert, window, flushSync }) {
		const target = new window.EventTarget();
		const state = module.makeState(0);
		const seen = [];
		const off = module.on(target, 'x', () => seen.push(state.v));
		let runs = 0;
		const destroy = module.inEffect(() => {
			runs++;
			target.dispatchEvent(new window.Event('x'));
		});
		flushSync();
		assert.equal(runs, 1);
		assert.deepEqual(seen, [0]);
		state.v = 1;
		flushSync();
		assert.equal(runs, 1);
		target.dispatchEvent(new window.Event('x'));
		assert.deepEqual(seen, [0, 1]);
		destroy();
		off();
	},
});
