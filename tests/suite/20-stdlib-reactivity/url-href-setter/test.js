import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.url.component', 'lib.reactivity.url.composite', 'lib.reactivity.url.set-same'],
	description: 'Assigning href re-runs exactly the readers of the component getters (protocol, username, password, hostname, port, pathname, search, hash) whose values it changes, for each of them in turn (the composite getters host, origin and href are covered by url-host-setter, url-origin and url-composite)',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://u:p@example.com:8080/p?q=1#h');
		const names = ['protocol', 'username', 'password', 'hostname', 'port', 'pathname', 'search', 'hash'];
		const runs = Object.fromEntries(names.map((n) => [n, 0]));
		const stops = names.map((n) =>
			m.watch([], () => {
				runs[n]++;
				return url[n];
			})
		);
		flushSync();
		const changes = {
			protocol: 'http://u:p@example.com:8080/p?q=1#h',
			username: 'http://v:p@example.com:8080/p?q=1#h',
			password: 'http://v:w@example.com:8080/p?q=1#h',
			hostname: 'http://v:w@example.org:8080/p?q=1#h',
			port: 'http://v:w@example.org:9090/p?q=1#h',
			pathname: 'http://v:w@example.org:9090/r?q=1#h',
			search: 'http://v:w@example.org:9090/r?q=2#h',
			hash: 'http://v:w@example.org:9090/r?q=2#k'
		};
		for (const n of names) {
			url.href = changes[n];
			flushSync();
			for (const other of names) {
				const expected = names.indexOf(other) <= names.indexOf(n) ? 2 : 1;
				assert.equal(runs[other], expected, `${other} after changing ${n} through href`);
			}
			assert.equal(url.href, changes[n]);
		}
		url.href = changes.hash;
		flushSync();
		assert.deepEqual(Object.values(runs), names.map(() => 2));
		stops.forEach((s) => s());
	}
});
