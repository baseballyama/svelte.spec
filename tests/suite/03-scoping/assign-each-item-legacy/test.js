import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.each-item"],
	description: "Near miss: in legacy mode each items may be assigned and bound",
	kind: 'compile',
	compileOptions: {runes: false},
	warnings: []
});
