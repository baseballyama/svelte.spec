import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.binding-order'],
	description: 'The source order of on: directives and bindings is kept when the element also has an action',
	kind: 'runtime',
	html: '<input />',
	ssrHtml: '<input value="a" />',
	test({ target, assert, logs, window }) {
		const input = target.querySelector('input');
		input.value = 'x';
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		assert.deepEqual(logs, [
			['before', 'a'],
			['after', 'x']
		]);
	}
});
