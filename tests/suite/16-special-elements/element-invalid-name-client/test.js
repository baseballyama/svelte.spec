import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.invalid-name-client'],
	description: 'On the client, an invalid element name makes creation throw InvalidCharacterError, handled like a render error (client only: server rendering throws dynamic_element_invalid_tag instead)',
	kind: 'runtime',
	modes: ['client'],
	html: '',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['InvalidCharacterError']);
	}
});
