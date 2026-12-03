import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.custom-properties", "renderer.attr.custom-properties-wrapper"],
	description: "A component with custom CSS properties is wrapped in a svelte-css-wrapper element whose style attribute holds them (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			// display: contents first, then the custom properties as a set; spacing around ':' normalized
			const decl = (s) => {
				const d = String(s).split(';').map((x) => x.trim()).filter(Boolean)
					.map((x) => x.slice(0, x.indexOf(':')).trim() + ': ' + x.slice(x.indexOf(':') + 1).trim());
				return [d[0], ...d.slice(1).sort()];
			};
			const wrapper = R.find(root, 'svelte-css-wrapper');
			assert.ok(wrapper);
			assert.equal(R.serialize(wrapper).replace(/ style="[^"]*"/, ''), '<svelte-css-wrapper><inner></inner></svelte-css-wrapper>');
			assert.deepEqual(decl(wrapper.attributes.style), ['display: contents', '--color: red', '--size: 3']);
			instance.grow();
			flushSync();
			assert.deepEqual(decl(wrapper.attributes.style), ['display: contents', '--color: red', '--size: 4']);
			
	}
});
