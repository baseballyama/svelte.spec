import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.native'],
	description: 'A slot element inside an each block renders one native slot per iteration; the children of the host are not duplicated, and the browser assigns them to the first slot (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-slot-in-each');
		const child = document.createElement('b');
		el.append(child);
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<div>0<slot></slot></div><div>1<slot></slot></div>');
		assert.equal(el.children.length, 1);
		const slots = el.shadowRoot.querySelectorAll('slot');
		assert.deepEqual(slots[0].assignedNodes(), [child]);
		assert.deepEqual(slots[1].assignedNodes(), []);
		el.setAttribute('n', '3');
		flushSync();
		assert.equal(el.shadowRoot.querySelectorAll('slot').length, 3);
		el.remove();
	}
});
