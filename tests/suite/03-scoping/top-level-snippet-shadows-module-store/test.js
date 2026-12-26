import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet"],
	description: "$foo in the instance script is accepted when the module script declares foo and a top-level snippet has the same name (what it evaluates to is implementation-defined)",
	kind: "compile",
	warnings: []
});
