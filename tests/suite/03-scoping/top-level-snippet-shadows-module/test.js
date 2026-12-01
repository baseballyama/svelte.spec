import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet-shadows-module"],
	description: "A top-level snippet shadows a module-script binding of the same name (reference defect: the generated module declares the name twice)",
	kind: 'runtime',
	html: "<p>snippet</p>"
});
