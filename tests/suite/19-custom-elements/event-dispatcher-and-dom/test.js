import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.event.dispatcher', 'ce.event.dom-listener', 'ce.event.remove'],
	description: 'Ported from custom-elements-samples/events: listeners added before and after the instance exists receive component events and DOM events; removing them after creation stops both (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-dispatcher-and-dom></ce-t-dispatcher-and-dom>';
		const el = host.firstChild;
		const events = [];
		const custom_before = () => events.push('before');
		const click_before = () => events.push('click_before');
		el.addEventListener('custom', custom_before);
		el.addEventListener('click', click_before);
		await Promise.resolve();
		el.addEventListener('custom', (e) => events.push(e.detail));
		el.addEventListener('click', () => events.push('click'));
		el.shadowRoot.querySelector('button').click();
		assert.deepEqual(events, ['before', 'foo', 'click_before', 'click']);
		el.removeEventListener('custom', custom_before);
		el.removeEventListener('click', click_before);
		el.shadowRoot.querySelector('button').click();
		assert.deepEqual(events, ['before', 'foo', 'click_before', 'click', 'foo', 'click']);
		host.remove();
	}
});
