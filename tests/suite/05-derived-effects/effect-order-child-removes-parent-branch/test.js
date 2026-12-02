import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.nested.destroy","effect.order.component"],
	description: "When the effect of a child component removes the {#if} branch containing its parent, the effect of the parent, which was scheduled in the same flush, does not run (ported from runtime-runes/effect-order-6)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [open, close] = target.querySelectorAll('button');
		open.click();
		flushSync();
		close.click();
		flushSync();
		assert.deepEqual(logs, [{ boolean: true, closed: false }]);
	}
});
