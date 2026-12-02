import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/async-transition-blockers
export default defineTest({
	spec: ['transition.params.lazy', 'transition.intro.async'],
	description: 'With experimental.async, the parameters of a transition may refer to state declared after a top-level await of the script; content created after the await is created after mount and hydrate have returned, so its intro plays even with the default intro option of hydrate',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, logs }) {
		await new Promise((r) => setTimeout(r, 10));
		await tick();
		assert.deepEqual(logs, ['ready']);
		assert.htmlEqual(target.innerHTML, '<div></div>');
	}
});
