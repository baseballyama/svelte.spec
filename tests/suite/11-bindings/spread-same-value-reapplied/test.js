import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.spread'],
	description:
		'Applying a spread attribute again changes a bound property only if the spread object gives it another value than before; the bound value is not assigned (client only: whether the first update after hydration writes the properties is the matter of other tests)',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance }) {
		const input = target.querySelector('input');
		const output = target.querySelector('output');
		assert.equal(input.value, 'bound');

		instance.spread('a', 'u');
		flushSync();
		assert.equal(input.title, 'u');
		assert.equal(input.value, 'bound');

		instance.spread('b', 'u');
		flushSync();
		assert.equal(input.value, 'b');
		assert.equal(output.textContent, 'bound');
	}
});
