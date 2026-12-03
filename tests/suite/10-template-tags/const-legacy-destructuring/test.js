import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.value', 'const.reactive'],
	description: 'In legacy mode const tag patterns with computed keys, string and numeric literal keys, nested rest elements and defaults bind the destructured values in each blocks and in the then and catch branches of await blocks, and follow changes of the variables they read (ported from runtime-legacy/const-tag-each-destructure, -computed-props, -computed-in-computed, -literals, -nested-rest and the corresponding const-tag-await-then-* samples). Client and hydrate: the promises are pending on the server',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(
			target.innerHTML,
			'<button>change</button><p>6 24 5 z 30+4=34 dflt</p><p>then 30 4</p><p>catch 350</p>'
		);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<button>change</button><p>-1 -1 5 z 300+4=304 dflt</p><p>then 300 4</p><p>catch 3500</p>'
		);
	}
});
