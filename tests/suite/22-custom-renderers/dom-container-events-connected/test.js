import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.dom-container-events'],
	description: 'A delegated event attribute of DOM content in a DOM container runs its handler exactly once per event, both while the container is not in the document and after the renderer puts the container into the document (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, target }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const container = R.find(root, 'dom-host').dom;
		const button = container.querySelector('button');
		button.click();
		flushSync();
		assert.equal(button.textContent, '1');
		target.append(container);
		try {
			button.click();
			flushSync();
			assert.equal(button.textContent, '2');
		} finally {
			container.remove();
		}
		await svelte.unmount(instance);
	}
});
