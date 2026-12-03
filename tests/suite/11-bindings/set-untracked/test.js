import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.set-untracked', 'bind.runtime.update'],
	description: 'The assignment made by a binding runs outside of any reaction, even when the event is dispatched from inside an effect (from the Svelte test effect-tracking-binding-set)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, logs, target, mode }) {
		// when a hydrated control loses its server-rendered value/checked/text default is implementation-defined (Annex E)
		if (mode === 'client') assert.htmlEqual(target.innerHTML, '<input type="text" /><output>everybody</output>');
		assert.deepEqual(logs, [false]);
	}
});
