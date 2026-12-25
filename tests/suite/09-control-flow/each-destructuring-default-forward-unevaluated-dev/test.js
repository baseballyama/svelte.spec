import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.tdz'],
	description: 'Development mode: a default value in the context pattern that refers to a binding declared later in the same pattern has no effect when it is not evaluated (see each-destructuring-default-forward-unevaluated for production mode)',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>152</p>'
});
