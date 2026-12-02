import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.value'],
	description: 'Events dispatched on $host() from event handlers reach listeners on the custom element, and stop after the listener is removed (ported from runtime-browser/custom-elements-samples/host-rune; client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ target, assert, tick }) {
		target.innerHTML = '<x-props-host-greeting></x-props-host-greeting>';
		const element = target.querySelector('x-props-host-greeting');
		const events = [];
		const handler = (e) => events.push(e.type, e.detail);
		element.addEventListener('greeting', handler);
		await tick();
		const [hello, bonjour] = element.shadowRoot.querySelectorAll('button');
		hello.click();
		bonjour.click();
		assert.deepEqual(events, ['greeting', 'hello', 'greeting', 'bonjour']);
		element.removeEventListener('greeting', handler);
		hello.click();
		assert.deepEqual(events, ['greeting', 'hello', 'greeting', 'bonjour']);
		target.innerHTML = '';
		await tick();
	}
});
