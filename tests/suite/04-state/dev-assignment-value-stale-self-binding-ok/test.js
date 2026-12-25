import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.assignment-value-stale-statement'],
	description: 'The assignments of bindings of svelte:self do not warn (bindings are not written on the server)',
	runtimeWarnings: [],
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	warnings: ['svelte_self_deprecated', 'svelte_self_deprecated'],
	test({ target, flushSync }) {
		for (const button of target.querySelectorAll('button')) button.click();
		flushSync();
	}
});
