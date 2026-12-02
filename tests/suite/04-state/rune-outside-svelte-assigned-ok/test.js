import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.outside-svelte"],
	description: "In development mode, once a value has been assigned to the global $bindable, reading it from a plain .js module returns that value instead of throwing (client only; the global is reset afterwards)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>42</p>'
});
