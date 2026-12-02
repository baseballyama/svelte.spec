import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.host', 'ce.prop.expando', 'ce.slot.native'],
	description: 'Ported from custom-elements-samples/events-slotted: a click on slotted light DOM content reaches a handler in the shadow root around the slot, which can call an expando property of $host() (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, logs }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-slotted-click><span></span></ce-t-slotted-click>';
		const el = host.firstChild;
		el.callback = () => console.log('called');
		await Promise.resolve();
		host.querySelector('span').click();
		assert.deepEqual(logs, ['called']);
		host.remove();
	}
});
