import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.outside-svelte"],
	description: "In development mode, reading the global $bindable from a plain .js module throws rune_outside_svelte (client only: the server and production builds throw a ReferenceError instead)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'rune_outside_svelte'
});
