import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.warning-ignored"],
	description: "svelte-ignore state_snapshot_uncloneable suppresses the warning (development mode)",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>1</p>',
	runtimeWarnings: { client: [], hydrate: [], server: [] }
});
