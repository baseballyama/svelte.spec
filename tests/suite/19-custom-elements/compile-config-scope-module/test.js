import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.config-scope', 'ce.class.extend'],
	description: 'The extend expression can use a function declared in the module script (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-config-scope-module');
		assert.equal(el.greet(), 'hi from module');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.innerHTML, '<p>child</p>');
		el.remove();
	}
});
