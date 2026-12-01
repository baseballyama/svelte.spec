import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.context-restored'],
	description: 'After a top-level await the component context is restored: getContext works, and context set before the await reaches children (client only; the server is covered by ssr-get-context-after-await)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>value</p><span>set before await</span>');
	}
});
