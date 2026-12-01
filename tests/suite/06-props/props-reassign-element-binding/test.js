import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.element-binding', 'props.reassign.local'],
	description: 'An element bind: on a non-bindable prop writes locally; the parent state is unchanged',
	kind: 'runtime',

	test({ target, assert, flushSync, window }) {
		const input = target.querySelector('input');
		input.value = 'typed';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'a');
		assert.equal(target.querySelector('span').textContent, 'typed');
	},

	testServer({ assert, html }) {
		assert.ok(html.includes('<p>a</p>'));
	}
});
