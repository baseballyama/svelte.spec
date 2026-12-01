import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.tree.markers"],
	description: "The only nodes that do not come from the markup are comments: no empty text nodes and no extra elements (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			const check = () => {
				const elements = R.findAll(root, 'x').length;
				const names = [];
				const walk = (n) => {
					if (n.type === 'element') names.push(n.name);
					if (n.type === 'text') assert.notEqual(n.data, '', 'no empty text nodes');
					for (const c of n.children ?? []) walk(c);
				};
				walk(root);
				return names.sort().join(',');
			};
			assert.equal(check(), 'b,box,i,i,k,s,yes');
			instance.update();
			flushSync();
			await tick();
			assert.equal(check(), 'b,box,i,i,i,k,no,s,v');
			
	}
});
