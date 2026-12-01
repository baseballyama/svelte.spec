import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.unchecked"],
	description: "Each, snippet, const tag and await bindings may start with $",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
