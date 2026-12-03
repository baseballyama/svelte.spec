import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.mount.context'],
	description: 'The context option of mount is visible to getContext in a component that uses a custom renderer and in its descendants, both when mounted with its renderer and when mounted into a DOM target across a crossing; the given Map is not modified (client only: the components are mounted with mount)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, target }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		const context = new Map([['message', 'hello']]);
		const a = svelte.mount(module.Scene, { target: root, renderer: r, context });
		flushSync();
		assert.equal(R.serialize(root), '<box>hello</box> <child>hello / set by scene</child>');
		assert.deepEqual([...context.keys()], ['message']);

		const host = document.createElement('div');
		target.append(host);
		const b = svelte.mount(module.Scene, { target: host, context: new Map([['message', 'dom']]) });
		flushSync();
		assert.equal(R.serialize(host), '<custom-root><box>dom</box> <child>dom / set by scene</child></custom-root>');
		await svelte.unmount(a);
		await svelte.unmount(b);
		host.remove();
	}
});
