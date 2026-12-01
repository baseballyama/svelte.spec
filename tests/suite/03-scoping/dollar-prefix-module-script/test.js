import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.prefix","scope.dollar.depth"],
	description: "A module-script variable whose name starts with $ is rejected",
	kind: 'compile-error',
	error: {code: "dollar_prefix_invalid"}
});
