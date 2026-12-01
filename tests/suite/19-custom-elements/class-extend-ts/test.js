import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.extend'],
	description: 'In a component with lang="ts", TypeScript annotations in the extend expression are removed and the returned class is defined (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-extend-ts');
		assert.equal(el.greet(), 'hello');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML.replace(/<style[^]*?<\/style>/g, ''), '<p>ts</p>');
		el.remove();
	}
});
