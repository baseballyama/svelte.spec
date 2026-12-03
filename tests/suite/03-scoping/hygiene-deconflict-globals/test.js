import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.hygiene'],
	description: 'User bindings named like globals that generated code may use (document, window, console, Error, Object, Map) denote the user bindings, together with svelte:head, svelte:window, svelte:body and a keyed each, also when the component name option is window (ported from runtime-legacy/deconflict-globals)',
	kind: 'runtime',
	compileOptions: { name: 'window' },
	head: '<title>Cute test</title>',
	html: '<p>I hereby declare Svelte the bestest framework.</p><p>nintendo sixty four</p><p>Woops.</p><p>42</p><p>false</p><p>w</p>',

	test({ assert, document }) {
		assert.equal(document.title, 'Cute test');
	}
});
