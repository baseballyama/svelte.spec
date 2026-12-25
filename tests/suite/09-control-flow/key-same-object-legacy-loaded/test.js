import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.same'],
	description: 'In runes mode a {#key} block whose key is evaluated again to the same object keeps its content, also when a legacy-mode component was loaded (expected failure: in production the reference uses the legacy comparison for a component without a component context and creates the content again)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,

	test({ target, assert, flushSync }) {
		const p = target.querySelector('p');
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('button').textContent, '1');
		assert.equal(target.querySelector('p'), p);
	}
});
