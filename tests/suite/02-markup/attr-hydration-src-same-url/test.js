import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.hydration-src-warning"],
	description: "No warning when the values resolve to the same URL",
	kind: "runtime",
	modes: ["hydrate"],
	compileOptions: {"dev":true},
	runtimeWarnings: []
});
