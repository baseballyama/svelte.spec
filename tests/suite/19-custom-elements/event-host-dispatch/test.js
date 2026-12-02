import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.event.dom-listener', 'ce.lifecycle.host'],
	description: 'Ported from custom-elements-samples/host-rune: DOM events dispatched on $host() reach listeners added before the instance exists, until they are removed (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-host-dispatch></ce-t-host-dispatch>';
		const el = host.firstChild;
		const events = [];
		const handle = (e) => events.push(e.type, e.detail);
		el.addEventListener('greeting', handle);
		await Promise.resolve();
		const buttons = el.shadowRoot.querySelectorAll('button');
		buttons[0].click();
		buttons[1].click();
		assert.deepEqual(events, ['greeting', 'hello', 'greeting', 'bonjour']);
		el.removeEventListener('greeting', handle);
		buttons[0].click();
		buttons[1].click();
		assert.deepEqual(events, ['greeting', 'hello', 'greeting', 'bonjour']);
		host.remove();
	}
});
