import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.value', 'api.hydratable.server.same-key', 'api.hydratable.server.script', 'api.hydratable.server.clobbering-equal'],
	description: 'In development mode, hydratable calls the first fn once per key and returns the first value for the same key; an equal second value does not fail the render; the head starts with one script',
	kind: 'ssr',
	compileOptions: { dev: true, experimental: { async: true } },
	html: '<p>true 1 second</p>',
	testServer({ head, assert, logs }) {
		assert.equal(logs.filter((l) => l === 'fn1').length, 1);
		const t = head.trim();
		assert.ok(t.startsWith('<script>'));
		assert.equal(t.match(/<script/g).length, 1);
	}
});
