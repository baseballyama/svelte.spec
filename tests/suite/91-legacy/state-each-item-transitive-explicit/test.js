import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-transitive'],
	description: 'Near miss: a binding declared with let and assigned by a reactive statement is not followed to the dependencies of that statement',
	kind: 'runtime',
	ssrHtml: '<input value="a" /><p>a</p>',
	test({ target, assert, flushSync, window }) {
		const input = target.querySelector('input');
		assert.equal(input.value, 'a');
		assert.equal(target.querySelector('p').textContent, 'a');
		input.value = 'zz';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'a');
	}
});
