import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.async-context'],
	description: 'hydratable called after an await in an instance script, and after an await in the instance script of a child component, belongs to the render: it does not throw, and the head starts with the script that transfers the values',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>after server</p> <span>child server</span>',
	testServer({ assert, logs, head }) {
		assert.deepEqual(logs.toSorted(), ['fn after', 'fn child']);
		const t = head.trim();
		assert.ok(t.startsWith('<script'));
		assert.equal(t.match(/<script/g).length, 1);
	}
});
