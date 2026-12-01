import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.instance-shadows-module"],
	description: "An instance declaration shadows a module declaration of the same name in the instance script and the template",
	kind: 'runtime',
	html: "<output>instance module</output>"
});
