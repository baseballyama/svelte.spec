import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'A member of a $state.raw object is not reactive and warns, on elements and on components; members read through accessors or a Proxy that read state are reactive and do not warn (from the Svelte test binding-property-static)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['binding_property_non_reactive', 'binding_property_non_reactive'],

	test({ target, assert, mode }) {
		// when a hydrated input loses its server-rendered value attribute is implementation-defined (Annex E)
		if (mode === 'client') assert.htmlEqual(target.innerHTML, '<input /><p>2</p><input /><input /><p>4</p><p>5</p>');
		const [p] = target.querySelectorAll('p');
		assert.equal(p.textContent, '2');
		assert.deepEqual([...target.querySelectorAll('input')].map((i) => i.value), ['2', '4', '5']);
	}
});
