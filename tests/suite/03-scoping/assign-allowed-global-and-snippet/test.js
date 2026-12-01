import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.allowed"],
	description: "Near miss: in runes mode, a bare global reference and a snippet name may be assigned",
	kind: 'compile',
	compileOptions: {runes: true}
});
