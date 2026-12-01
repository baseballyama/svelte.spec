import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.spread","renderer.attr.name-case"],
	description: "On an element with a spread attribute, keys that begin with $$ and keys whose first two characters are a case variant of \"on\" other than \"on\" are not set; a key beginning with \"on\" adds a listener; without a spread, such names are ordinary attributes (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		assert.deepEqual(state.trace.filter((t) => t.includes(' box ')).sort(), ['addEventListener box lyText {}', 'setAttribute box normal [number 5]']);
		assert.deepEqual(R.find(root, 'box').attributes, { normal: 5 });
		assert.deepEqual(R.find(root, 'g').attributes, { Onfoo: 2, ONX: 3 });
	}
});
