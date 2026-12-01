import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.generics"],
	description: "The generics attribute is not interpreted",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
