import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.attr.name-case'],
	description: 'The attributes defaultValue, defaultChecked and selected, written directly or spread with truthy values, reach the renderer under their names as written (camelCase kept, never lowercased or renamed); checked is written with the value true, since whether a valueless or falsy checked is present is implementation-defined; their values are implementation-defined and are not checked (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const [direct, spread, checkDirect, checkSpread] = R.findAll(root, 'input');
		const names = (el) => Object.keys(el.attributes).sort();
		assert.deepEqual(names(direct), ['defaultValue']);
		assert.deepEqual(names(spread), ['defaultValue']);
		assert.deepEqual(names(checkDirect), ['checked', 'defaultChecked', 'type']);
		assert.deepEqual(names(checkSpread), ['defaultChecked', 'selected', 'type']);
		assert.deepEqual(names(R.find(root, 'select')), ['defaultValue']);
		assert.deepEqual(names(R.find(root, 'option')), ['selected']);
	}
});
