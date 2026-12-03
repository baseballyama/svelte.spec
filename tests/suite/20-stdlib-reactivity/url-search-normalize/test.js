import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.url.component', 'lib.reactivity.url.set-same'],
	description: 'Readers of search observe the value normalized by the built-in setter: a missing "?" is added, a lone "?" becomes the empty string, and a write that normalizes to the current value re-runs nothing (ported from "url.search normalizes value" of src/reactivity/url.test.ts)',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://svelte.dev');
		const log = [];
		const stop = m.watch(log, () => url.search);
		flushSync();
		url.search = 'foo=bar';
		flushSync();
		url.search = '?foo=bar';
		flushSync();
		url.search = '?baz=qux';
		flushSync();
		url.search = '?';
		flushSync();
		url.search = '';
		flushSync();
		assert.deepEqual(log, ['', '?foo=bar', '?baz=qux', '']);
		assert.equal(url.href, 'https://svelte.dev/');
		stop();
	}
});
