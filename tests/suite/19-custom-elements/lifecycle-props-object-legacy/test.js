import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.attributes', 'ce.lifecycle.unknown-attributes', 'ce.lifecycle.reserved'],
	description: 'Ported from custom-elements-samples/$$props: in legacy mode $$props contains every attribute of the host and $$restProps the ones that are not declared props, without reserved entries (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-props-object-legacy name="world" answer="42" test="svelte"></ce-t-props-object-legacy>';
		await Promise.resolve();
		assert.htmlEqual(
			host.firstChild.shadowRoot.innerHTML,
			`
				<p>name: world</p>
				<p>$$props: {"name":"world","answer":"42","test":"svelte"}</p>
				<p>$$restProps: {"answer":"42","test":"svelte"}</p>
			`
		);
		host.remove();
	}
});
