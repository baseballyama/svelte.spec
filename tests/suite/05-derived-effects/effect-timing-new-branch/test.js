import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.timing.mount"],
	description: "Effects of content created during a flush (for example a newly shown if branch) run in the same flush, after that content is in the document",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['child effect', true]]);
	}
});
