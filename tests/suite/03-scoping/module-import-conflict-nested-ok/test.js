import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.module-import-conflict', 'scope.resolution'],
	description: 'Near miss: variables in function bodies of either script may have the name of a module-script import, which stays visible elsewhere',
	kind: 'runtime',
	html: '<p>imported local</p>'
});
