import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.tdz'],
	description: 'Development mode, legacy mode: a default value in the context pattern that refers to a binding declared later in the same pattern throws a ReferenceError, caught by the boundary (svelte test each-block-destructured-default-before-initialised; client only: server rendering is covered by each-destructuring-default-tdz-server, and the boundary does not catch the error there)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true, runes: false },
	html: '<p>ReferenceError</p>'
});
