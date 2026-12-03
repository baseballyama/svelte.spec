import { defineTest } from '#harness';

/** the declarations of a style String, spacing around ':' normalized; display: contents first, then the rest as a set */
const decl = (s) => {
	const d = String(s)
		.split(';')
		.map((x) => x.trim())
		.filter(Boolean)
		.map((x) => x.slice(0, x.indexOf(':')).trim() + ': ' + x.slice(x.indexOf(':') + 1).trim());
	return [d[0], ...d.slice(1).sort()];
};

export default defineTest({
	spec: ['renderer.attr.custom-properties', 'renderer.attr.custom-properties-wrapper', 'renderer.cross.host'],
	description: 'A DOM component with custom properties inside custom renderer content is wrapped in a svelte-css-wrapper element created by the custom renderer; the crossing into the DOM is created inside the wrapper, and the wrapper style is updated (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const box = R.find(root, 'box');
		const wrapper = R.find(root, 'svelte-css-wrapper');
		assert.ok(wrapper);
		assert.equal(wrapper.parent, box);
		assert.deepEqual(decl(wrapper.attributes.style), ['display: contents', '--color: red']);
		assert.deepEqual(state.connections.map((c) => c.kind), ['host']);
		assert.equal(state.connections[0].context.parent, wrapper);
		const host = R.find(root, 'dom-host');
		assert.equal(host.parent, wrapper);
		assert.equal(host.dom.querySelector('p')?.textContent, 'dom');
		instance.set('blue');
		flushSync();
		assert.deepEqual(decl(wrapper.attributes.style), ['display: contents', '--color: blue']);
		assert.equal(R.find(root, 'dom-host'), host);
	}
});
