import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.host'],
	description: '$host() in a hosted instance returns the element, already while the instance script runs (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-lifecycle-host');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>host ce-t-lifecycle-host true</p>');
		el.remove();
	}
});
