import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.equality"],
	description: "An effect that depends on a chain of deriveds re-runs only when the last derived of the chain changes (ported from runtime-runes/derived-stale-value)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const button = target.querySelector('button');
		for (let i = 0; i < 4; i++) {
			button.click();
			flushSync();
		}
		assert.deepEqual(logs, [0, 2, 4]);
	}
});
