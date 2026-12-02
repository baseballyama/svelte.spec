import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.tag-change', 'svelte-element.attributes'],
	description: 'In legacy mode, the attributes and on: directives of svelte:element are applied to the element created for a new tag',
	kind: 'runtime',
	html: '<div style="color: red;">Foo</div><button>h1</button><output>0</output>',
	test({ target, flushSync, assert }) {
		const div = target.querySelector('div');
		div.click();
		flushSync();
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<h1 style="color: red;">Foo</h1><button>h1</button><output>1</output>');
		assert.notEqual(target.querySelector('h1'), div);
		target.querySelector('h1').click();
		flushSync();
		assert.equal(target.querySelector('output').textContent, '2');
	}
});
