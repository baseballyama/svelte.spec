import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign', 'legacy.state.each-item-transitive'],
	description: 'bind: on an item of an each block over an implicitly declared reactive binding invalidates the bindings that the reactive statement depends on',
	kind: 'runtime',
	ssrHtml: '<input value="a" /><p>a</p>',
	test({ target, assert, flushSync, window }) {
		const input = target.querySelector('input');
		assert.equal(input.value, 'a');
		assert.equal(target.querySelector('p').textContent, 'a');
		input.value = 'zz';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'zz');
	}
});
