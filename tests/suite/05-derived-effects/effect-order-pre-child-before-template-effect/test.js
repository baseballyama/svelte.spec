import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.order.siblings"],
	description: "A $effect created by a $effect.pre of the instance script runs before a $effect created by a function called from a template expression (ported from runtime-runes/effect-order-5)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['effect 1', 'effect 2']);
	}
});
