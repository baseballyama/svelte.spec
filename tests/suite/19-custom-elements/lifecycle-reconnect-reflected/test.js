import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.reconnect', 'ce.prop.get', 'ce.reflect.update'],
	description: 'A value of a reflected prop changed by the instance is stored for the host by reflection (unconverted), so after the instance is destroyed the property returns it and a new instance created on reconnection receives it; compare prop-get-after-destroy for a prop that is not reflected (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-reconnect-reflected');
		el.setAttribute('count', '5');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<button>5</button>');
		el.shadowRoot.querySelector('button').click();
		flushSync();
		assert.equal(el.getAttribute('count'), '7');
		el.remove();
		await Promise.resolve();
		assert.equal(el.shadowRoot.innerHTML, '');
		assert.equal(el.count, 7);
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<button>7</button>');
		el.remove();
	}
});
