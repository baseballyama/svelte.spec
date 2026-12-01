import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.url.composite"],
	description: "href, toString and toJSON re-run on any change; host on hostname and port; origin on protocol, hostname and port",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://example.com:8080/p');
		const readers = {
			href: () => url.href,
			toString: () => url.toString(),
			toJSON: () => JSON.stringify({ url }),
			host: () => url.host,
			origin: () => url.origin
		};
		const runs = Object.fromEntries(Object.keys(readers).map((k) => [k, 0]));
		const stops = Object.entries(readers).map(([k, fn]) =>
			m.watch([], () => {
				runs[k]++;
				return fn();
			})
		);
		flushSync();
		const step = (fn, expected) => {
			fn();
			flushSync();
			assert.deepEqual(runs, expected);
		};
		step(() => (url.pathname = '/q'), { href: 2, toString: 2, toJSON: 2, host: 1, origin: 1 });
		step(() => (url.hash = '#x'), { href: 3, toString: 3, toJSON: 3, host: 1, origin: 1 });
		step(() => (url.port = '9090'), { href: 4, toString: 4, toJSON: 4, host: 2, origin: 2 });
		step(() => (url.hostname = 'example.org'), { href: 5, toString: 5, toJSON: 5, host: 3, origin: 3 });
		step(() => (url.protocol = 'http:'), { href: 6, toString: 6, toJSON: 6, host: 3, origin: 4 });
		step(() => (url.host = 'a.test:1'), { href: 7, toString: 7, toJSON: 7, host: 4, origin: 5 });
		assert.equal(url.href, 'http://a.test:1/q#x');
		assert.equal(JSON.stringify(url), '"http://a.test:1/q#x"');
		stops.forEach((s) => s());
	}
});
