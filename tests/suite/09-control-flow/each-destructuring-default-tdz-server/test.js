import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.tdz'],
	description: 'Server rendering throws a ReferenceError when an evaluated default value of the context pattern refers to an identifier declared later in the same pattern, in runes mode and in legacy mode; the components are rendered with render() from svelte/server inside a module so that the non-Svelte error can be observed (server only: on the client in production mode the value is implementation-defined, and development mode is covered by each-destructuring-default-tdz-dev)',
	kind: 'runtime',
	modes: ['server'],

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), { runes: 'ReferenceError', legacy: 'ReferenceError' });
	}
});
