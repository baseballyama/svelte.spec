import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.event.spread', 'event.svelte-element'],
	description: "An event attribute of a svelte:element without a spread attribute adds no listener while the handler is nullish, and the listener is removed when the handler becomes nullish (client only: the component is mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },

	async test({ module, assert, flushSync, logs }) {
		const { svelte, R } = module;
		const state = R.reset();
		const trace = () => state.trace.filter((t) => t.includes('EventListener'));
		const root = R.default.createFragment();
		const scene = svelte.mount(module.Scene, { target: root, renderer: R.default });
		flushSync();
		assert.deepEqual(trace(), []);
		scene.set(() => console.log('first'));
		flushSync();
		assert.equal(trace().length, 1);
		assert.match(trace()[0], /^addEventListener box foo/);
		scene.set(() => console.log('second'));
		flushSync();
		assert.equal(trace().length, 1);
		R.fire(R.find(root, 'box'), 'foo');
		assert.deepEqual(logs, ['second']);
		scene.set(null);
		flushSync();
		assert.equal(trace().length, 2);
		assert.match(trace()[1], /^removeEventListener box foo/);
	}
});
