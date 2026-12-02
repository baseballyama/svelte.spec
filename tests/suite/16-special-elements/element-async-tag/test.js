import { defineTest } from '#harness';

const buttons = '<button>reset</button><button>h1</button><button>h2</button>';

export default defineTest({
	spec: ['svelte-element.create', 'svelte-element.tag-change'],
	description: 'In async mode, the tag expression of a svelte:element may await; the element is created once the value is known, and kept while a new value is pending (client only: the server waits for the promise)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: buttons + '<p>pending</p>',
	async test({ target, tick, assert }) {
		const [reset, h1, h2] = target.querySelectorAll('button');
		h1.click();
		await tick();
		assert.htmlEqual(target.innerHTML, buttons + '<h1>hello</h1>');
		reset.click();
		await tick();
		assert.htmlEqual(target.innerHTML, buttons + '<h1>hello</h1>');
		h2.click();
		await tick();
		assert.htmlEqual(target.innerHTML, buttons + '<h2>hello</h2>');
	}
});
