import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.reconnect'],
	description: 'Connecting an element again after its instance was destroyed creates a new instance with the stored props but fresh internal state (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs }) {
		const el = document.createElement('ce-t-reconnect');
		el.setAttribute('name', 'a');
		document.body.append(el);
		await Promise.resolve();
		el.shadowRoot.querySelector('button').click();
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<button>a 1</button>');
		el.remove();
		await Promise.resolve();
		assert.equal(el.shadowRoot.innerHTML, '');
		el.name = 'b';
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<button>b 0</button>');
		assert.deepEqual(logs, ['init a', 'init b']);
		el.remove();
	}
});
