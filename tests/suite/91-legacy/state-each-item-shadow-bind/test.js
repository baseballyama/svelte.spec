import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign', 'legacy.state.each-item'],
	description: 'bind: to a member of an each context that shadows the collection binding writes into the item (ported from runtime-legacy/each-block-scope-shadow-bind-3)',
	kind: 'runtime',
	ssrHtml: '<div>Hello World <input value="Hello"></div><div>Sapper App <input value="Sapper"></div>',
	test({ target, assert, flushSync, window }) {
		const text = () => [...target.querySelectorAll('div')].map((d) => d.textContent.replace(/\s+/g, ' ').trim());
		const [first, second] = target.querySelectorAll('input');
		assert.deepEqual(text(), ['Hello World', 'Sapper App']);
		assert.deepEqual([first.value, second.value], ['Hello', 'Sapper']);
		first.value = 'Awesome';
		first.dispatchEvent(new window.Event('input'));
		flushSync();
		second.value = 'Foo';
		second.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.deepEqual(text(), ['Awesome World', 'Foo App']);
		assert.equal(target.querySelectorAll('div input').length, 2);
	}
});
