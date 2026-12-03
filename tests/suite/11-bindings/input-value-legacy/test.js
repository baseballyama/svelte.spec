import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.initial', 'bind.value.input-event', 'bind.runtime.update'],
	description: 'In legacy mode bind:value binds a component variable (here an exported prop) in both directions and reactive statements see the assigned value (from the Svelte tests hydration/binding-input and server-side-rendering/bindings)',
	kind: 'runtime',
	compileOptions: { runes: false },
	ssrHtml: '<input value="world" /><p>Hello WORLD!</p>',

	test({ target, assert, flushSync, mode }) {
		// when a hydrated control loses its server-rendered value/checked/text default is implementation-defined (Annex E)
		if (mode === 'client') assert.htmlEqual(target.innerHTML, '<input /><p>Hello WORLD!</p>');
		const [input] = target.querySelectorAll('input');
		assert.equal(input.value, 'world');
		input.value = 'everybody';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		const [p] = target.querySelectorAll('p');
		assert.equal(p.textContent, 'Hello EVERYBODY!');
	}
});
