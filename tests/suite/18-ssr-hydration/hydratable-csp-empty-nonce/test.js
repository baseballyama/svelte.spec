import { defineTest } from '#harness';

/** parses server output with the DOM, so that the serialization of the markup (quoting, attribute order) is not compared */
const parse = (html) => {
	const t = document.createElement('template');
	t.innerHTML = html;
	return t.content;
};
const script_of = (head) => parse(head).querySelector('script');

export default defineTest({
	spec: ['api.hydratable.csp.nonce-empty', 'api.render.csp-invalid'],
	description: 'An empty nonce in the csp option behaves as an absent nonce: the hydratable script has no nonce attribute, and it can be combined with hash',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		const empty = await module.run({ nonce: '' });
		assert.equal(script_of(empty.head).hasAttribute('nonce'), false);
		assert.deepEqual(empty.hashes.script, []);

		const both = await module.run({ nonce: '', hash: true });
		assert.equal(script_of(both.head).hasAttribute('nonce'), false);
		assert.equal(both.hashes.script.length, 1);
	}
});
