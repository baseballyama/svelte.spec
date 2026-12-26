import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.event.on'],
	description: "The function returned by on() removes the listener with the renderer that added it, also when no custom renderer or another one is current when it is called (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },

	async test({ module, assert, flushSync }) {
		const { svelte, Scene, Other, R, O } = module;
		const listeners = (state) => state.trace.filter((t) => t.includes('EventListener'));
		const errors = [];
		const results = [];
		for (const other of [false, true]) {
			R.reset();
			O.state.trace.length = 0;
			const offs = [];
			svelte.mount(Scene, { target: R.default.createFragment(), renderer: R.default, props: { offs } });
			flushSync();
			try {
				// called by the host, or in an effect of a component of another renderer
				if (other) {
					svelte.mount(Other, { target: O.default.createFragment(), renderer: O.default, props: { offs } });
					flushSync();
				} else offs[0]();
			} catch (e) {
				errors.push(e.message);
			}
			results.push([listeners(R.state), listeners(O.state)]);
		}
		const calls = ['addEventListener box foo {"capture":true}', 'removeEventListener box foo {"capture":true}'];
		assert.deepEqual([errors, results], [[], [[calls, []], [calls, []]]]);
	}
});
