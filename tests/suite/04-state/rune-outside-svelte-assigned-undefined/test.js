import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.rune.outside-svelte'],
	description: 'In development mode, an assignment of undefined to the global $bindable does not count as an assigned value: reading it still throws rune_outside_svelte (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'rune_outside_svelte'
});
