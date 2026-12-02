import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.nested.destroy","effect.teardown.order","effect.teardown.values"],
	description: "When an effect re-runs, its nested effect is destroyed (teardown first) before its own teardown runs, both seeing the values from before the writes; the nested effect, although its own dependency was written, does not run again (ported from runtime-runes/nested-effect-conflict)",
	kind: "runtime",
	modes: ["client","hydrate"],
	async test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		await Promise.resolve();
		assert.deepEqual(logs, ['top level', ['inner', 0], ['destroy inner', 0], ['destroy outer', 0]]);
	}
});
