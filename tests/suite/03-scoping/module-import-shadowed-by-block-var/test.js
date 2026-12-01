import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.module-import-conflict"],
	description: "Near miss: a var declared in a block of the instance script is not at the top level and is not rejected, although it is hoisted",
	kind: 'compile'
});
