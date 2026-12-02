import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-namespace', 'scope.top-level-snippet-shadows-module'],
	description: 'Near miss: a top-level snippet may have the name of an instance import, which is declared in the module scope; the snippet shadows it',
	kind: 'runtime',
	html: '<p>snippet</p>'
});
