import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-binding"],
	description: "Binding a prop that the parent does not pass (it uses its $bindable fallback) to a child does not warn ownership_invalid_binding (port of runtime-runes/ownership-invalid-binding-bindable-fallback; development mode)",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>{}</p>',
	runtimeWarnings: []
});
