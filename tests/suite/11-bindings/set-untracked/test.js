import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.set-untracked', 'bind.runtime.update'],
	description: 'The assignment made by a binding runs outside of any reaction, even when the event is dispatched from inside an effect (from the Svelte test effect-tracking-binding-set)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<input type="text" /><output>everybody</output>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [false]);
	}
});
