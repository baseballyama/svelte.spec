import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.allowed"],
	description: "Near miss: let, var, function, class bindings and shadowing parameters may be assigned",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
