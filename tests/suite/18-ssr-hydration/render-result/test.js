import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.result', 'api.render.html-alias', 'ssr.output.body'],
	description: 'A render result read synchronously has head and body strings, stable across reads; html equals body; the body has no svelte:head content',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert }) {
		const r = module.run();
		assert.equal(typeof r.head, 'string');
		assert.equal(typeof r.body, 'string');
		assert.htmlEqual(r.body, '<h1>Hello world</h1>');
		assert.htmlEqual(r.head, '<meta name="description" content="world">');
		assert.equal(r.head2, r.head);
		assert.equal(r.body2, r.body);
		assert.equal(r.html, r.body);
		assert.equal(r.then, 'function');
	}
});
