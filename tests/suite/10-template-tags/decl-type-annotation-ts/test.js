import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.syntax'],
	description: 'With lang="ts" the declarators of a declaration tag may have type annotations, which have no effect',
	kind: 'runtime',
	html: '<p>2 a undefined 3</p>'
});
