import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.import-hoisting"],
	description: "An import of the instance script is visible in the module script",
	kind: 'runtime',
	html: "<output>imported</output>"
});
