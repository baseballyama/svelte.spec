import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.hygiene-globals'],
	description: 'A global reference whose name the implementation might use internally still denotes the global',
	kind: 'runtime',
	html: '<p>frantgp</p><p><span>f</span></p>'
});
