import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/async-transition-blockers
export default defineTest({
	spec: ['transition.params.lazy'],
	description: 'With experimental.async, the parameters of a transition may refer to state declared after a top-level await of the script; on mount (intro true by default) the intro plays with that state. Whether the intro option applies to such a directive is implementation-defined, so in hydrate mode only the rendered content is checked',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, logs, mode }) {
		await new Promise((r) => setTimeout(r, 10));
		await tick();
		if (mode === 'client') assert.deepEqual(logs, ['ready']);
		assert.htmlEqual(target.innerHTML, '<div></div>');
	}
});
