import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.nullish"],
	description: "An attribute (or spread property) whose initial value is undefined or null is not passed to setAttribute; when a value becomes nullish, removeAttribute is called (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const calls = () => state.trace.filter((t) => / [ab] /.test(t));
		assert.ok(!calls().some((t) => t.startsWith('setAttribute')), 'no setAttribute for an initial nullish value');
		state.trace.length = 0;
		instance.set(1);
		flushSync();
		assert.deepEqual(calls().sort(), ['setAttribute a hidden [number 1]', 'setAttribute a title [number 1]', 'setAttribute b x [number 1]', 'setAttribute b y [number 1]']);
		state.trace.length = 0;
		instance.set(undefined);
		flushSync();
		assert.deepEqual(calls().sort(), ['removeAttribute a hidden', 'removeAttribute a title', 'removeAttribute b x', 'removeAttribute b y']);
		assert.deepEqual(R.find(root, 'a').attributes, {});
		assert.deepEqual(R.find(root, 'b').attributes, {});
	}
});
