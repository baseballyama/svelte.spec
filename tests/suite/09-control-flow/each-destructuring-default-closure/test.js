import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern'],
	description: 'A function in a default value of the context pattern can refer to an identifier that the pattern declares later, and the identifier is initialized when the function is called',
	kind: 'runtime',
	html: '<p>2</p>'
});
