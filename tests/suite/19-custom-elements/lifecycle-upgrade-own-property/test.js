import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.upgrade'],
	description: 'A prop property set on an element before its class is defined is used unconverted as the initial prop, and the shadowing own property is removed (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-upgrade></ce-t-upgrade>';
		const el = host.firstChild;
		el.config = { a: 1 };
		assert.ok(Object.hasOwn(el, 'config'));
		customElements.define('ce-t-upgrade', instance.element);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>object {"a":1}</p>');
		assert.ok(!Object.hasOwn(el, 'config'));
		el.config = { b: 2 };
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>object {"b":2}</p>');
		host.remove();
	}
});
