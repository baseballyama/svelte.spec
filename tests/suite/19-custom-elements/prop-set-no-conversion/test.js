import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-no-conversion'],
	description: 'Values assigned to properties of props that are not Boolean are passed unchanged, whatever the configured type (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-prop-set-no-conversion');
		el.n = '12';
		el.list = '[1]';
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>string "12" string "[1]"</p>');
		el.n = 3;
		el.list = [2];
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>number 3 object [2]</p>');
		el.remove();
	}
});
