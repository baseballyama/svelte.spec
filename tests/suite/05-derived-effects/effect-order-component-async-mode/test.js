import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.order.component"],
	description: "With experimental.async, the $effect of a child component runs before the top-level $effect of its parent, on mount and on later flushes",
	kind: "runtime",
	modes: ["client","hydrate"],
	compileOptions: {"experimental":{"async":true}},
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['child', 0], ['parent', 0], ['child', 1], ['parent', 1]]);
	}
});
