import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.duplicate'],
	description: 'A modifier given twice is accepted and has the effect of giving it once',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, logs }) {
		const b = target.querySelector('button');
		b.click();
		b.click();
		assert.deepEqual(logs, ['x']);
	}
});
