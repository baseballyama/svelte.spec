import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.runes-false', 'scope.global'],
	description: 'With runes: false, a store subscription to an undeclared name that is not a global throws a ReferenceError when evaluated',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<p>ReferenceError</p>'
});
