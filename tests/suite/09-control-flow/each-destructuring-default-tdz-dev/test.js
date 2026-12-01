import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.tdz'],
	description: 'Development mode: a default value in the context pattern that refers to a binding declared later in the same pattern throws a ReferenceError, caught by the boundary (client only, see each-destructuring-default-tdz)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>ReferenceError</p>'
});
