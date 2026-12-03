import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-snippet-shadows-module', 'scope.module-scope'],
	description: 'A top-level snippet that does not reference instance state shadows a module-script binding of the same name in the template, while the module script still sees its own binding (reference defect: the generated module declares the name twice)',
	kind: 'runtime',
	html: '<p>snippet</p><b>string</b>'
});
