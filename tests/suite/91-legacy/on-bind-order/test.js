import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.binding-order'],
	description: 'An on:input written before bind:value runs before the bound value is updated; one written after it runs after',
	kind: 'runtime',
	html: '<input /><input />',
	ssrHtml: '<input value="a" /><input value="a" />',
	test({ target, assert, logs, window }) {
		const [a, b] = target.querySelectorAll('input');
		a.value = 'x';
		a.dispatchEvent(new window.Event('input', { bubbles: true }));
		b.value = 'y';
		b.dispatchEvent(new window.Event('input', { bubbles: true }));
		assert.deepEqual(logs, [
			['before', 'a'],
			['after', 'y']
		]);
	}
});
