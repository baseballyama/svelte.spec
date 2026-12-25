import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.hydrate.user-input', 'bind.value.initial'],
	description: 'When the value sanitization of the element changes the value that the server rendered, the value property differs from the defaultValue property, so hydration assigns it to the bound value; a client mount keeps the bound value',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, mode }) {
		flushSync();
		const [text, number] = target.querySelectorAll('input');
		assert.equal(text.value, 'ab');
		assert.equal(number.value, '');
		assert.deepEqual(
			JSON.parse(target.querySelector('output').textContent),
			mode === 'client' ? ['a\nb', 'abc'] : ['ab', null]
		);
	}
});
