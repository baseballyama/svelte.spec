import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign'],
	description: 'Binding to the context binding of an each block writes the element of the collection',
	kind: 'runtime',
	ssrHtml: '<input value="a"><input value="b"><p>a,b</p>',
	test({ target, assert, flushSync, window }) {
		assert.deepEqual([...target.querySelectorAll('input')].map((i) => i.value), ['a', 'b']);
		assert.htmlEqual(target.querySelector('p').innerHTML, 'a,b');
		const input = target.querySelectorAll('input')[0];
		input.value = 'z';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'z,b');
	}
});
