import { defineTest } from '#harness';

export default defineTest({
	spec: [
		'ce.class.observed-attributes',
		'ce.compile.boolean-inference',
		'ce.prop.set-sync',
		'ce.compile.accessor-legacy-undefined'
	],
	description: 'In legacy mode, export let declarations are declared props: they are observed, a Boolean initializer makes a listed prop Boolean, property assignments update synchronously, and undefined is stored as is (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		assert.deepEqual(instance.element.observedAttributes, ['flag', 'name']);
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-legacy-props flag="no"></ce-t-legacy-props>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true n nn</p>');
		el.name = 'y';
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true y yy</p>');
		el.name = undefined;
		assert.equal(el.name, undefined);
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true  NaN</p>');
		host.remove();
	}
});
