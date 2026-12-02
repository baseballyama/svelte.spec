import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.upgrade', 'ce.compile.no-define', 'ce.prop.set-sync'],
	description: 'Ported from custom-elements-samples/set-property-before-mounted: a prop property set on an element before user code defines the class is the initial prop, and later assignments go through the accessor (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, instance }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-upgrade-legacy red white></ce-t-upgrade-legacy>';
		const ce = host.firstChild;
		ce.prop = 1;
		customElements.define('ce-t-upgrade-legacy', instance.element);
		await Promise.resolve();
		const p = ce.shadowRoot.querySelector('p');
		assert.equal(p.textContent, '1');
		assert.equal(Object.prototype.hasOwnProperty.call(ce, 'prop'), false);
		ce.prop = 2;
		assert.equal(p.textContent, '2');
		host.remove();
	}
});
