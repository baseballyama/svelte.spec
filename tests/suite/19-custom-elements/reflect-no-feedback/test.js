import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.reflect.no-feedback"],
	description: "Writing a reflected attribute does not convert it back: the prop keeps the same object (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-reflect-no-feedback');
		document.body.append(el);
		await Promise.resolve();
		const value = { a: 1 };
		el.o = value;
		flushSync();
		assert.equal(el.getAttribute('o'), '{"a":1}');
		await Promise.resolve();
		flushSync();
		assert.equal(el.o, value);
		el.remove();
	}
});
