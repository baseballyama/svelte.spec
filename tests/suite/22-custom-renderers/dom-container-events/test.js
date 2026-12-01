import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.cross.dom-container-events"],
	description: "Event attributes of DOM content rendered into a DOM container work although the container is not in the document (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			const container = R.find(root, 'dom-host').dom;
			assert.equal(container.isConnected, false);
			container.querySelector('button').click();
			flushSync();
			assert.equal(container.querySelector('button').textContent, '1');
			container.querySelector('span').dispatchEvent(new MouseEvent('mouseenter'));
			flushSync();
			assert.equal(container.querySelector('button').textContent, '11');
			
	}
});
