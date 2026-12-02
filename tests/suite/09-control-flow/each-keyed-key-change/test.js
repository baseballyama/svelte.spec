import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.insert', 'each.keyed.remove', 'each.keyed.order'],
	description: 'When the key of an element changes because the element is mutated, its old item is removed and a new item is created in its place (svelte test each-updates-8)',
	kind: 'runtime',
	html: '<button>add</button><button>commit</button><div><p>first</p><p>message 1</p></div>',

	test({ target, assert, flushSync }) {
		const [add, commit] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		add.click();
		flushSync();
		const second = div.children[2];
		assert.htmlEqual(div.innerHTML, '<p>first</p><p>message 1</p><p>message 2</p>');

		commit.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '<p>first</p><p>message 1</p><p>message 2</p>');
		assert.notEqual(div.children[2], second);

		add.click();
		flushSync();
		commit.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '<p>first</p><p>message 1</p><p>message 2</p><p>message 3</p>');
	}
});
