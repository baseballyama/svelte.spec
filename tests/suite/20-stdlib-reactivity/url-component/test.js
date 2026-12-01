import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.url.component"],
	description: "Each component getter re-runs only when its own component changes",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://user:pw@example.com:8080/p?q=1#h');
		const names = ['protocol', 'username', 'password', 'hostname', 'port', 'pathname', 'search', 'hash'];
		const runs = Object.fromEntries(names.map((n) => [n, 0]));
		const stops = names.map((n) =>
			m.watch([], () => {
				runs[n]++;
				return url[n];
			})
		);
		flushSync();
		const writes = {
			protocol: 'http:',
			username: 'u2',
			password: 'p2',
			hostname: 'example.org',
			port: '9090',
			pathname: '/q',
			search: '?q=2',
			hash: '#k'
		};
		for (const n of names) {
			url[n] = writes[n];
			flushSync();
			for (const other of names) {
				const expected = names.indexOf(other) <= names.indexOf(n) ? 2 : 1;
				assert.equal(runs[other], expected, `${other} after writing ${n}`);
			}
			assert.equal(url[n], writes[n]);
		}
		stops.forEach((s) => s());
	}
});
