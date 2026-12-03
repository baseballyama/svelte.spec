import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.no-context'],
	description: 'A hosted instance does not see the contexts of the component whose template contains its element (no server mode: hosted instances exist only on the client; hydrate creates the instance from the server-rendered host)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { customElement: true },
	html: '<ce-t-no-context></ce-t-no-context>',

	async test({ assert, target }) {
		await Promise.resolve();
		const el = target.querySelector('ce-t-no-context');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>undefined false</p>');
	}
});
