import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign', 'legacy.state.each-item'],
	description: 'bind: to a member of an each context that shadows the collection binding writes into the item (ported from runtime-legacy/each-block-scope-shadow-bind-3)',
	kind: 'runtime',
	html: '<div>Hello World <input></div><div>Sapper App <input></div>',
	ssrHtml: '<div>Hello World <input value="Hello"></div><div>Sapper App <input value="Sapper"></div>',
	test({ target, assert, flushSync, window }) {
		const [first, second] = target.querySelectorAll('input');
		first.value = 'Awesome';
		first.dispatchEvent(new window.Event('input'));
		flushSync();
		second.value = 'Foo';
		second.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>Awesome World <input></div><div>Foo App <input></div>');
	}
});
