import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.input-clear', 'attr.spread.update'],
	description: 'A spread value that is undefined before and after an update is not applied again when another property changes: the default value, and what the user has entered, stay',
	kind: 'runtime',
	modes: ['client', 'hydrate'], // it updates state
	test: ({ target, assert, flushSync }) => {
		const [a, b] = target.querySelectorAll('input');
		b.value = 'typed';
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual([a.title, b.title], ['y', 'y']);
		assert.deepEqual([a.value, b.value], ['d', 'typed']);
	}
});
