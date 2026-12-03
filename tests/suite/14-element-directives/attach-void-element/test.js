import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.call', 'attach.svelte-element'],
	description: 'Attachments apply to void elements, written directly or rendered by svelte:element',
	kind: 'runtime',
	html: '<input><input>',
	test({ target, assert }) {
		const inputs = target.querySelectorAll('input');
		assert.equal(inputs[0].value, 'set from attachment');
		assert.equal(inputs[1].value, 'set from attachment');
	}
});
