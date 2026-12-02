import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values"],
	description: "A derived that a teardown function reads, and that the effect itself does not read, has the value computed from the values before the writes, whether or not the template reads it (ported from runtime-runes/derived-cleanup-old-value)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const button = target.querySelector('button');
		for (let i = 0; i < 3; i++) {
			button.click();
			flushSync();
		}
		assert.deepEqual(logs, ['count: 1', 'squared: 1', 'count: 2', 'squared: 4', 'count: 3', 'squared: 9', 'count: 4']);
	}
});
