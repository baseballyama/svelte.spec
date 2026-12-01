import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.nullish","renderer.attr.update"],
	description: "A null or undefined attribute value calls removeAttribute instead of setAttribute; other changes call setAttribute with the new value (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			const box = R.find(root, 'box');
			assert.equal(r.hasAttribute(box, 'a'), false);
			assert.ok(!state.trace.some((t) => t.startsWith('setAttribute box a')));
			state.trace.length = 0;
			instance.set(1);
			flushSync();
			assert.deepEqual(state.trace, ['setAttribute box a [number 1]']);
			instance.set(undefined);
			flushSync();
			assert.deepEqual(state.trace, ['setAttribute box a [number 1]', 'removeAttribute box a']);
			assert.equal(r.hasAttribute(box, 'a'), false);
			instance.set('x');
			flushSync();
			instance.set(false);
			flushSync();
			assert.equal(box.attributes.a, false);
			assert.deepEqual(state.trace.slice(2), ['setAttribute box a x', 'setAttribute box a [boolean false]']);
			
	}
});
