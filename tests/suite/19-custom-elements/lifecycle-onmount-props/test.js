import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.no-flush', 'ce.lifecycle.attributes', 'ce.prop.get'],
	description: 'Ported from custom-elements-samples/oncreate: onMount runs at the flush after the instance is created and sees the props from the attributes; props it assigns are readable through the properties of the element (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-onmount-props prop></ce-t-onmount-props>';
		const el = host.firstChild;
		await Promise.resolve();
		assert.equal(el.wasCreated, undefined);
		await Promise.resolve();
		await Promise.resolve();
		assert.equal(el.wasCreated, true);
		assert.equal(el.propsInitialized, true);
		host.remove();
	}
});
