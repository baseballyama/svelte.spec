import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet-dollar"],
	description: "Near miss: a root snippet named $count is accepted when the instance script does not reference $count",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
