import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.same'],
	description: 'When the re-evaluated component name yields the same component, the existing instance is kept',
	kind: 'runtime',
	html: '<button>replace</button><p>A</p>',

	test({ target, assert, flushSync, logs }) {
		const p = target.querySelector('p');
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p'), p);
		assert.deepEqual(logs, ['mount A']);
	}
});
