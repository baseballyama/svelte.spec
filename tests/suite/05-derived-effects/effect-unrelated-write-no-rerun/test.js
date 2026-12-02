import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.deps.sync","effect.pre.like-effect","effect.order.pre-before-user"],
	description: "Writing a value that an effect or a $effect.pre did not read does not re-run it; within one flush the $effect.pre runs before the $effect (ported from runtime-runes/effect, pre-effect and effects-order)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [b1, b2] = target.querySelectorAll('button');
		b1.click();
		b2.click();
		flushSync();
		assert.deepEqual(logs, [['pre', 0], ['effect', 0], ['pre', 1], ['effect', 1]]);
		b2.click();
		flushSync();
		assert.deepEqual(logs, [['pre', 0], ['effect', 0], ['pre', 1], ['effect', 1]]);
	}
});
