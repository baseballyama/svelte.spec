import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.generics"],
	description: "The generics attribute is not interpreted, even if it is not valid TypeScript and [TS] is false",
	kind: 'compile',
	warnings: []
});
