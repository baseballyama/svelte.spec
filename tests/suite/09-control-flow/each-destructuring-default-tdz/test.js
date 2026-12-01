import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.tdz'],
	description: 'A default value in the context pattern that refers to a binding declared later in the same pattern throws a ReferenceError, caught by the boundary (client only: on the server the error escapes render() and is not a Svelte error code the harness can match; reference bug: the production client build reads the compiled getter instead)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>ReferenceError</p>'
});
