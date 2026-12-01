import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.shadow-init'],
	description: 'A shadow object is passed to attachShadow; the instance renders into the returned closed shadow root (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-shadow-init');
		assert.deepEqual({ ...el.init }, { mode: 'closed' });
		assert.equal(el.shadowRoot, null);
		assert.equal(el.root.mode, 'closed');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.root.innerHTML, '<p>closed</p>');
		assert.equal(el.innerHTML, '');
		el.remove();
	}
});
