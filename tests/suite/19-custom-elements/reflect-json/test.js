import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.reflect.json"],
	description: "A reflected Object or Array prop is written as JSON.stringify of its value (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-reflect-json');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.getAttribute('o'), '{"a":1}');
		assert.equal(el.getAttribute('list'), '[1,"b"]');
		el.o = { a: 2, b: [true] };
		flushSync();
		assert.equal(el.getAttribute('o'), '{"a":2,"b":[true]}');
		el.remove();
	}
});
