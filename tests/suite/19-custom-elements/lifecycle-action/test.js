import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.no-flush', 'ce.prop.set-sync', 'ce.lifecycle.destroy'],
	description: 'Ported from custom-elements-samples/action: an action in a hosted instance runs at the first flush, is updated when the prop is set through the property, and is destroyed with the instance (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-action name="foo"></ce-t-action>';
		await Promise.resolve();
		await Promise.resolve();
		const el = host.firstChild;
		const events = el.events;
		assert.deepEqual(events, ['foo']);
		el.name = 'bar';
		assert.deepEqual(events, ['foo', 'bar']);
		host.innerHTML = '';
		await Promise.resolve();
		assert.deepEqual(events, ['foo', 'bar', 'destroy']);
		host.remove();
	}
});
