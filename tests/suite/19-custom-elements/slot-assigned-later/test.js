import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.native', 'ce.slot.fallback'],
	description: 'Ported from custom-elements-samples/html-slots: native slots hold their fallback content, and children appended to the host after the instance is created are assigned to them by the browser (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert }) {
		const el = document.createElement('ce-t-slot-assigned-later');
		document.body.append(el);
		await Promise.resolve();
		const [slot0, slot1] = el.shadowRoot.children[0].children;
		assert.equal(slot0.localName, 'slot');
		assert.equal(slot0.hasAttribute('name'), false);
		assert.equal(slot0.assignedNodes().length, 0);
		assert.htmlEqual(slot0.innerHTML, '<p>default fallback content</p>');
		assert.equal(slot1.localName, 'slot');
		assert.equal(slot1.name, 'foo');
		assert.htmlEqual(slot1.innerHTML, '<p>foo fallback content</p>');
		const default_content = document.createElement('strong');
		el.append(default_content);
		const named_content = document.createElement('strong');
		named_content.slot = 'foo';
		el.append(named_content);
		assert.deepEqual(slot0.assignedNodes(), [default_content]);
		assert.deepEqual(slot1.assignedNodes(), [named_content]);
		el.remove();
	}
});
