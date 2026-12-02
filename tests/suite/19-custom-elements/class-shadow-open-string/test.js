import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.shadow-default', 'ce.lifecycle.target'],
	description: 'shadow: "open" attaches an open shadow root in the constructor, and the instance renders into it (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-shadow-open-string');
		assert.ok(el.shadowRoot);
		assert.equal(el.shadowRoot.mode, 'open');
		assert.equal(el.shadowRoot.innerHTML, '');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>content</p>');
		assert.equal(el.innerHTML, '');
		el.remove();
	}
});
