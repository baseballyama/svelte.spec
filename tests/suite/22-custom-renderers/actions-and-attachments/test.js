import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.use-attach"],
	description: "Actions and attachments receive the element created by the renderer (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			flushSync();
			assert.deepEqual(logs, [['action', 'box', 1], ['attach', 'box']]);
			instance.hide();
			flushSync();
			assert.deepEqual(logs.slice(2).sort(), ['destroy', 'detach']);
			
	}
});
