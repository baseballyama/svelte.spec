import { defineTest } from '#harness';

const html = '<svelte-css-wrapper style="display: contents; --width: 10rem;"><p>child</p></svelte-css-wrapper>';

export default defineTest({
	spec: ['async.hydrate.resolved', 'css.custom-property.wrapper'],
	description: 'A component whose custom property depends on async work is hydrated: the server-rendered wrapper and content are kept',
	kind: 'runtime',
	isolate: true,
	compileOptions: { experimental: { async: true } },
	ssrHtml: html,

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, html);
	}
});
