import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.observed-attributes'],
	description: 'A declared prop that is named like a property of Object.prototype is part of the props definition (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-props-inherited-name a="1" tostring="2"></ce-t-props-inherited-name>';
		await Promise.resolve();
		assert.htmlEqual(host.firstChild.shadowRoot.innerHTML, '<p>12</p>');
		assert.deepEqual(host.firstChild.constructor.observedAttributes, ['a', 'tostring']);
		host.remove();
	}
});
