import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved', 'if.update.switch'],
	description: 'After hydration, content that waits for a script await and is the only content of a block can be removed and created again, and is then removed together with the enclosing block (reduced from the Svelte test async-component-dom-ownership)',
	kind: 'runtime',
	isolate: true,
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		const wait = async () => {
			await new Promise((resolve) => setTimeout(resolve, 0));
			await tick();
		};
		await wait();
		const [outer, inner] = target.querySelectorAll('button');
		const div = target.querySelector('div');
		assert.htmlEqual(div.innerHTML, '<p>ready</p>');
		inner.click();
		await wait();
		assert.htmlEqual(div.innerHTML, '');
		inner.click();
		await wait();
		assert.htmlEqual(div.innerHTML, '<p>ready</p>');
		outer.click();
		await wait();
		assert.htmlEqual(div.innerHTML, '');
	}
});
