import { defineTest } from '#harness';

const script_of = (head) => /<script([^>]*)>([\s\S]*)<\/script>/.exec(head);

export default defineTest({
	spec: ['api.hydratable.csp.nonce-empty', 'api.render.csp-invalid'],
	description: 'An empty nonce in the csp option behaves as an absent nonce: the hydratable script has no nonce attribute, and it can be combined with hash',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		const empty = await module.run({ nonce: '' });
		const [, attrs] = script_of(empty.head);
		assert.equal(attrs.trim(), '');
		assert.deepEqual(empty.hashes.script, []);

		const both = await module.run({ nonce: '', hash: true });
		const [, attrs2] = script_of(both.head);
		assert.equal(attrs2.trim(), '');
		assert.equal(both.hashes.script.length, 1);
	}
});
