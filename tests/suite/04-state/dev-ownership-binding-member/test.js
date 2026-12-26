import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-binding","props.ownership.binding"],
	description: "Binding a child to a member of an unbound prop whose value is a state proxy warns in development mode",
	kind: "runtime",
	compileOptions: {"dev":true},
	html: "<i>object</i>",
	runtimeWarnings: ["ownership_invalid_binding"]
});
