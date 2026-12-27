import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.input-clear'],
	description: 'An input keeps its default value (checkedness) when a value (checked) that the merged object did not have becomes null',
	kind: 'runtime',
	modes: ['client', 'hydrate'], // it updates state
	test: ({ target, assert, flushSync }) => {
		const [text, box] = target.querySelectorAll('input');
		assert.deepEqual([text.value, box.checked], ['d', true]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual([text.value, box.checked], ['d', true]);
		assert.deepEqual([text.defaultValue, box.defaultChecked], ['d', true]);
	}
});
