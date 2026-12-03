import { defineTest } from '#harness';
import { createHash } from 'node:crypto';

/** parses server output with the DOM, so that the serialization of the markup (quoting, attribute order) is not compared */
const parse = (html) => {
	const t = document.createElement('template');
	t.innerHTML = html;
	return t.content;
};
const script_of = (head) => parse(head).querySelector('script');

export default defineTest({
	spec: ['api.hydratable.csp.nonce', 'api.hydratable.csp.hash', 'api.hydratable.csp.none'],
	description: 'The csp option adds a nonce attribute to the hydratable script, or a sha256 hash of its text to hashes.script; without it there is neither',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		const none = await module.run();
		assert.equal(script_of(none.head).hasAttribute('nonce'), false);
		assert.deepEqual(none.hashes.script, []);

		const nonce = await module.run({ nonce: 'abc123' });
		assert.equal(script_of(nonce.head).getAttribute('nonce'), 'abc123');
		assert.deepEqual(nonce.hashes.script, []);

		const hash = await module.run({ hash: true });
		const script = script_of(hash.head);
		assert.equal(script.hasAttribute('nonce'), false);
		const text = script.textContent;
		const expected = 'sha256-' + createHash('sha256').update(text, 'utf8').digest('base64');
		assert.deepEqual(hash.hashes.script, [expected]);
	}
});
