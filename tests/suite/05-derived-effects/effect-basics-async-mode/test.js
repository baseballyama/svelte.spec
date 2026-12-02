import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.timing.mount","effect.timing.update","effect.pre.timing","effect.order.pre-before-user","effect.teardown.rerun","effect.teardown.values"],
	description: "With experimental.async, $effect.pre runs before the DOM update and $effect after it, the teardown runs before the re-run with the previous values, and effects run after mount",
	kind: "runtime",
	modes: ["client","hydrate"],
	compileOptions: {"experimental":{"async":true}},
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, [['pre', 0, ''], ['effect', 0, '0']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['pre', 0, ''], ['effect', 0, '0'], ['pre', 1, '0'], ['teardown', 0], ['effect', 1, '1']]);
	}
});
