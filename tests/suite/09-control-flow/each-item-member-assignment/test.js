import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.context-bindings","scope.assign.allowed"],
	description: "Mutating a property of the each context, or binding to it, is allowed",
	kind: 'compile',
	warnings: []
});
