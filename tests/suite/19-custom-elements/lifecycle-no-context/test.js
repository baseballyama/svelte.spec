import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.no-context'],
	description: 'A hosted instance does not see the contexts of the component whose template contains its element (client only: hosted instances exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },
	html: '<ce-t-no-context></ce-t-no-context>',

	async test({ assert, target }) {
		await Promise.resolve();
		const el = target.querySelector('ce-t-no-context');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>undefined false</p>');
	}
});
