import { defineTest } from '#harness';
import { createHash } from 'node:crypto';

const script_of = (head) => /<script([^>]*)>([\s\S]*)<\/script>/.exec(head);

export default defineTest({
	spec: ['api.hydratable.csp.nonce', 'api.hydratable.csp.hash', 'api.hydratable.csp.none'],
	description: 'The csp option adds a nonce attribute to the hydratable script, or a sha256 hash of its text to hashes.script; without it there is neither',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		const none = await module.run();
		const [, attrs0] = script_of(none.head);
		assert.equal(attrs0.trim(), '');
		assert.deepEqual(none.hashes.script, []);

		const nonce = await module.run({ nonce: 'abc123' });
		const [, attrs1] = script_of(nonce.head);
		assert.equal(attrs1.trim(), 'nonce="abc123"');
		assert.deepEqual(nonce.hashes.script, []);

		const hash = await module.run({ hash: true });
		const [, attrs2, text] = script_of(hash.head);
		assert.equal(attrs2.trim(), '');
		const expected = 'sha256-' + createHash('sha256').update(text, 'utf8').digest('base64');
		assert.deepEqual(hash.hashes.script, [expected]);
	}
});
