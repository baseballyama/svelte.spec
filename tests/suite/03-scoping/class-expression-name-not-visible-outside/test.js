import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.class-expression'],
	description: 'Near miss: the name of a class expression denotes the class inside its body and is not visible outside it',
	kind: 'runtime',
	html: '<p>true undefined</p>'
});
