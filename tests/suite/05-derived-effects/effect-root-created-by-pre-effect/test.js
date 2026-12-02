import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root.independent","effect.root.destroy"],
	description: "An effect root created by a $effect.pre is not destroyed when that $effect.pre re-runs; it is destroyed when its destroy function is called (ported from runtime-runes/effect-root-5)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [b1, b2] = target.querySelectorAll('button');
		b1.click();
		flushSync();
		assert.deepEqual(logs, [0, 1]);
		b1.click();
		flushSync();
		assert.deepEqual(logs, [0, 1, 2]);
		b2.click();
		flushSync();
		assert.deepEqual(logs, [0, 1, 2]);
	}
});
