import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.params.write-no-read"],
	description: "A reaction that only writes a SvelteURLSearchParams does not depend on it",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const params = new m.SvelteURLSearchParams();
		const url = new m.SvelteURL('https://example.com');
		let runs = 0;
		const stop = m.watch([], () => {
			runs++;
			params.append('a', String(runs));
			params.set('b', String(runs));
			params.delete('c');
			params.sort();
			url.searchParams.set('foo', 'bar');
		});
		flushSync();
		params.append('c', '1');
		flushSync();
		assert.equal(runs, 1);
		assert.equal(url.search, '?foo=bar');
		stop();
	}
});
