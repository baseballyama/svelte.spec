import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign'],
	description: 'bind: to a binding of a destructured each context with a default value writes the property of the item (ported from runtime-legacy/each-block-destructured-default-binding)',
	kind: 'runtime',
	ssrHtml: '<input value="cat"><span>4</span><input value="bird"><span>2</span><p>cat,bird</p>',
	test({ target, assert, flushSync, window }) {
		const inputs = target.querySelectorAll('input');
		assert.deepEqual([...inputs].map((i) => i.value), ['cat', 'bird']);
		assert.deepEqual([...target.querySelectorAll('span')].map((s) => s.textContent), ['4', '2']);
		assert.htmlEqual(target.querySelector('p').innerHTML, 'cat,bird');
		inputs[1].value = 'owl';
		inputs[1].dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'cat,owl');
	}
});
