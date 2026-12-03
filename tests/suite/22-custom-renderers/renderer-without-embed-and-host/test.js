import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.interface.operations'],
	description: 'A renderer that has neither embed nor host renders content that does not cross renderers (components, snippets, children and a keyed each block of the same renderer), updates it and unmounts it (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R, R2 } = module;
		const r = R2.default;
		assert.equal('embed' in r, false);
		assert.equal('host' in r, false);
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		assert.equal(R.serialize(root), '<list><child>1<label>1</label></child><child>2<label>2</label></child></list>');
		instance.update();
		flushSync();
		assert.equal(R.serialize(root), '<list><child>2<label>2</label></child><child>3<label>3</label></child></list>');
		await svelte.unmount(instance);
		assert.equal(R.serialize(root), '');
	}
});
