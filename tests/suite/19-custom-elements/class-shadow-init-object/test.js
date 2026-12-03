import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.shadow-init', 'ce.slot.native', 'ce.compile.css-injected'],
	description: 'A shadow object is passed to attachShadow; the instance renders into the returned closed shadow root, including its native slot elements and its style sheet (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const before = document.head.querySelectorAll('style').length;
		const el = document.createElement('ce-t-shadow-init');
		assert.deepEqual({ ...el.init }, { mode: 'closed' });
		assert.equal(el.shadowRoot, null);
		assert.equal(el.root.mode, 'closed');
		el.append('light');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		const slot = el.root.querySelector('slot');
		assert.ok(slot);
		assert.equal(slot.assignedNodes().length, 1);
		assert.equal(el.root.querySelectorAll('style').length, 1);
		assert.equal(document.head.querySelectorAll('style').length, before);
		el.root.querySelectorAll('style').forEach((s) => s.remove());
		assert.htmlEqual(el.root.innerHTML, '<p>closed</p><slot></slot>');
		assert.htmlEqual(el.innerHTML, 'light');
		el.remove();
	}
});
