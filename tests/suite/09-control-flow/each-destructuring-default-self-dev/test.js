import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.tdz'],
	description: 'Development mode: a default value in the context pattern that refers to the identifier that it is the default value of throws a ReferenceError, caught by the boundary (client only: the boundary does not catch the error during server rendering)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>ReferenceError</p>'
});
