import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.module-scope","scope.instance-scope","scope.resolution"],
	description: "Module bindings are visible everywhere; instance bindings are not visible in the module script",
	kind: 'runtime',
	html: "<output>hello HELLO instance undefined</output>"
});
