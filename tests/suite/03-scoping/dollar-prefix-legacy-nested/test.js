import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.depth","scope.dollar.unchecked"],
	description: "Near miss: in legacy mode, declarations inside an instance function body may start with $",
	kind: 'compile',
	compileOptions: {runes: false},
	warnings: ["perf_avoid_nested_class"]
});
