import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.params.write-no-read', 'lib.reactivity.url.params-to-url', 'lib.reactivity.params.set-collapse'],
	description: 'Writing url.searchParams in an effect does not make the effect depend on the params or on the URL; a set that changes the list of values of a name updates href even when the joined values are equal (ported from "url.searchParams writes do not create a reactive dependency" and "url.searchParams.set updates url when duplicate values collapse to the same joined string" of src/reactivity/url.test.ts)',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://svelte.dev');
		let runs = 0;
		const stop = m.watch([], () => {
			runs++;
			url.searchParams.set('foo', 'bar');
			url.searchParams.append('x', String(runs));
		});
		flushSync();
		url.searchParams.append('y', '1');
		url.hash = '#h';
		flushSync();
		assert.equal(runs, 1);
		assert.equal(url.href, 'https://svelte.dev/?foo=bar&x=1&y=1#h');
		stop();

		const url2 = new m.SvelteURL('https://svelte.dev?a=ab&a=c');
		const log = [];
		const stop2 = m.watch(log, () => url2.href);
		flushSync();
		url2.searchParams.set('a', 'abc');
		flushSync();
		assert.deepEqual(log, ['https://svelte.dev/?a=ab&a=c', 'https://svelte.dev/?a=abc']);
		stop2();
	}
});
