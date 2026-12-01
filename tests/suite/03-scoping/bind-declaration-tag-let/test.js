import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.binding-const","scope.assign.allowed"],
	description: "Near miss: bind: to a let declaration tag binding is accepted",
	kind: 'compile',
	compileOptions: {runes: true}
});
