import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-binding","props.ownership.binding"],
	description: "No warning when the bound member is not a state proxy, or when the prop was itself received with bind:",
	kind: "runtime",
	compileOptions: {"dev":true},
	html: "<i>string</i><i>object</i>",
	runtimeWarnings: []
});
