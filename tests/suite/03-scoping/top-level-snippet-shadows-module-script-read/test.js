import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-snippet-shadows-module', 'scope.top-level-snippet'],
	description: 'At the top level of the instance script, the name of a top-level snippet that is also declared by the module script resolves to the snippet (reference defect: the value is that of the module binding)',
	kind: 'runtime',
	html: '<p>snippet 1</p><i>function</i>'
});
