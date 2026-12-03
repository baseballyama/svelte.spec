import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign', 'legacy.reactive.dependencies'],
	description: 'bind:value on the context of an each block over a const array writes the element and invalidates the array, so a reactive statement that depends on it runs again (ported from runtime-legacy/reactive-function-called-reassigned)',
	kind: 'runtime',
	ssrHtml: '<input value="1"><input value="2"><input value="3">',
	test({ target, assert, flushSync, logs, window }) {
		assert.deepEqual([...target.querySelectorAll('input')].map((i) => i.value), ['1', '2', '3']);
		assert.deepEqual(logs, ['1,2,3']);
		const input = target.querySelector('input');
		input.value = 'h';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.deepEqual(logs, ['1,2,3', 'h,2,3']);
	}
});
