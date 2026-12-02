import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.get', 'ce.lifecycle.reconnect'],
	description: 'While an instance exists a declared prop property returns the value in the instance; after the instance is destroyed it returns the value last stored for the host (here the attribute value), and that is what a new instance receives (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-prop-get-destroy');
		assert.equal(el.count, undefined);
		el.setAttribute('count', '5');
		assert.equal(el.count, '5');
		document.body.append(el);
		await Promise.resolve();
		el.shadowRoot.querySelector('button').click();
		flushSync();
		assert.equal(el.count, 7);
		el.remove();
		await Promise.resolve();
		assert.equal(el.count, '5');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<button>5</button>');
		el.remove();
	}
});
