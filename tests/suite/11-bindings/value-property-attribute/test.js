import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.property'],
	description: 'bind:value writes the value property: a text input gets no value attribute, while the value property of a hidden input reflects the attribute, so the write sets it (client only: the server renders the value attribute)',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync }) {
		const [text, hidden] = target.querySelectorAll('input');
		assert.equal(text.value, 'a');
		assert.equal(text.getAttribute('value'), null);
		assert.equal(hidden.value, 'a');
		assert.equal(hidden.getAttribute('value'), 'a');

		target.querySelector('button').click();
		flushSync();
		assert.equal(text.value, 'b');
		assert.equal(text.getAttribute('value'), null);
		assert.equal(hidden.value, 'b');
		assert.equal(hidden.getAttribute('value'), 'b');
	}
});
