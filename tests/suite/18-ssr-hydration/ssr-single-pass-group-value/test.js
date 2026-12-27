import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'Server rendering evaluates the value attribute of an input with bind:group once',
	kind: 'ssr',
	html: '<input type="radio" checked value="a"> <input type="checkbox" checked value="b">',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['radio', 'checkbox']);
	}
});
