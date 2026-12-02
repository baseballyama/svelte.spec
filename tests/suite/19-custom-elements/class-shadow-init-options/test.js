import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.shadow-init', 'ce.class.extend'],
	description: 'A shadow object literal is passed to attachShadow as is, when the element is constructed (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-shadow-init-options');
		assert.deepEqual(el.init, {
			mode: 'open',
			delegatesFocus: true,
			clonable: true,
			serializable: true,
			slotAssignment: 'manual'
		});
		assert.equal(el.shadowRoot.mode, 'open');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<h1>Hello world!</h1>');
		el.remove();
	}
});
