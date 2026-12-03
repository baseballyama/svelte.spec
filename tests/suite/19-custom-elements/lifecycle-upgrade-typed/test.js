import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.upgrade'],
	description: 'A pre-upgrade own property of a typed prop (Boolean, Number) is used as the initial prop value without any conversion (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-upgrade-typed></ce-t-upgrade-typed>';
		const el = host.firstChild;
		el.flag = 'yes';
		el.n = '12';
		customElements.define('ce-t-upgrade-typed', instance.element);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>"yes" "12"</p>');
		assert.equal(el.flag, 'yes');
		assert.equal(el.n, '12');
		assert.ok(!Object.hasOwn(el, 'flag'));
		assert.ok(!Object.hasOwn(el, 'n'));
		el.flag = 'later';
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true "12"</p>');
		host.remove();
	}
});
