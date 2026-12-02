import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.checkbox'],
	description: 'An undefined bound value of a checkbox group counts as an empty array: no member is checked, and a change assigns a new array (from the Svelte test binding-input-group-undefined)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		a.click();
		flushSync();
		assert.equal(output.textContent, '["first"]');
		button.click();
		flushSync();
		assert.equal(output.textContent, '');
		assert.deepEqual([a.checked, b.checked], [false, false]);
		b.click();
		flushSync();
		assert.equal(output.textContent, '["second"]');
	}
});
