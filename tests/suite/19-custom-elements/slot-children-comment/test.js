import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.children'],
	description: 'A comment node child of the host counts as a default-slot child: the instance receives a children prop (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-slot-children-comment');
		el.append(document.createComment('c'));
		const empty = document.createElement('ce-t-slot-children-comment');
		document.body.append(el, empty);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>has</p><slot></slot>');
		assert.htmlEqual(empty.shadowRoot.innerHTML, '<p>none</p><slot></slot>');
		el.remove();
		empty.remove();
	}
});
