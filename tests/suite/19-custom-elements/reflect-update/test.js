import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.reflect.update", "ce.reflect.plain"],
	description: "A reflected prop assigned by the component updates its attribute when the change is flushed; a Number is written as its String (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-reflect-update');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		assert.equal(el.getAttribute('count'), '0');
		el.shadowRoot.querySelector('button').click();
		assert.equal(el.getAttribute('count'), '0');
		flushSync();
		assert.equal(el.getAttribute('count'), '1');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<button>1</button>');
		el.remove();
	}
});
