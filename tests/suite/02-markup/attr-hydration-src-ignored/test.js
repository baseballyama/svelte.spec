import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.runtime","attr.runtime.hydration-src-warning"],
	description: "svelte-ignore hydration_attribute_changed suppresses the dev warning",
	kind: "runtime",
	modes: ["hydrate"],
	compileOptions: {"dev":true},
	runtimeWarnings: []
});
