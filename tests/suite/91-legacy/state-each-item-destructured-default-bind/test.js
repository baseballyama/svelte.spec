import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign'],
	description: 'bind: to a binding of a destructured each context with a default value writes the property of the item (ported from runtime-legacy/each-block-destructured-default-binding)',
	kind: 'runtime',
	html: '<input><span>4</span><input><span>2</span><p>cat,bird</p>',
	ssrHtml: '<input value="cat"><span>4</span><input value="bird"><span>2</span><p>cat,bird</p>',
	test({ target, assert, flushSync, window }) {
		const inputs = target.querySelectorAll('input');
		inputs[1].value = 'owl';
		inputs[1].dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'cat,owl');
	}
});
