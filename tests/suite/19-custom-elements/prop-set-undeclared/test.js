import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-undeclared'],
	description: 'Setting the property of a prop that is only listed in the props configuration updates the instance at the next flush (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-prop-set-undeclared');
		el.extra = 'a';
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>n a</p>');
		el.extra = 'b';
		assert.equal(el.extra, 'b');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>n a</p>');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>n b</p>');
		el.remove();
	}
});
