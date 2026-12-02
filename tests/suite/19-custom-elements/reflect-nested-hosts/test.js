import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.reflect.boolean', 'ce.compile.boolean-inference', 'ce.reflect.update', 'ce.data.svelte-element', 'ce.data.defined-no-setter'],
	description: 'Ported from custom-elements-samples/reflect-attributes: a host inside another host receives a Boolean prop as a property and reflects it (as a Boolean, inferred from its initializer); a static attribute without value and without setter is set to "true"; turning the prop off removes both reflected attributes (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-reflect-outer red white></ce-t-reflect-outer>';
		await Promise.resolve();
		await Promise.resolve();
		const outer = host.firstChild;
		const inner = outer.shadowRoot.querySelector('ce-t-reflect-widget');
		assert.equal(outer.getAttribute('red'), '');
		assert.equal(inner.getAttribute('red'), '');
		assert.equal(inner.getAttribute('white'), 'true');
		assert.equal(inner.shadowRoot.textContent, 'true');
		outer.shadowRoot.querySelector('button').click();
		flushSync();
		await Promise.resolve();
		flushSync();
		assert.equal(outer.hasAttribute('red'), false);
		assert.equal(inner.hasAttribute('red'), false);
		assert.equal(inner.shadowRoot.textContent, 'false');
		host.remove();
	}
});
