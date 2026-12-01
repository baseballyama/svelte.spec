import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.interface.operations"],
	description: "The implementation uses no property of the renderer object other than the listed operations, embed and host (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const allowed = new Set(['createFragment', 'createElement', 'createText', 'createComment', 'getNodeType', 'getText', 'setText', 'getAttribute', 'setAttribute', 'removeAttribute', 'hasAttribute', 'getFirstChild', 'getLastChild', 'getNextSibling', 'getParent', 'insert', 'remove', 'addEventListener', 'removeEventListener', 'embed', 'host']);
			const proxy = module.R2.default;
			const proxyRoot = proxy.createFragment();
			const instance = svelte.mount(module.Scene, { target: proxyRoot, renderer: proxy });
			flushSync();
			instance.update();
			flushSync();
			await tick();
			await svelte.unmount(instance);
			assert.deepEqual([...module.R2.used].filter((key) => !allowed.has(key)), []);
			assert.deepEqual(proxyRoot.children, []);
			
	}
});
