import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.module-import-conflict', 'scope.instance-shadows-module'],
	description: 'A function declaration of the instance script named like a module-script import shadows the import in the instance script and the template; the module script still sees the import',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p>function imported</p>'
});
