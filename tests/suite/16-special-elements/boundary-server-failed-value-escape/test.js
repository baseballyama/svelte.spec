import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.failed-serialization', 'svelte-boundary.hydrate.failed'],
	description: 'A transformError value containing comment delimiters does not inject markup into the server output, and hydration passes the original value to the failed snippet and to onerror (hydrate only: the server render needs transformError)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, document, logs, assert }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const results = globalThis.__spec16_escape_html;
		delete globalThis.__spec16_escape_html;
		for (let i = 0; i < instance.queries.length; i++) {
			const query = instance.queries[i];
			const d = document.createElement('div');
			d.innerHTML = results[i];
			document.body.appendChild(d);
			try {
				assert.equal(d.querySelector('img'), null);
				assert.equal(d.querySelectorAll('p').length, 1);
				assert.equal(d.querySelector('p.error').textContent, query);
				const p = d.querySelector('p');
				logs.length = 0;
				const exports = hydrate(Child, { target: d, props: { query } });
				await Promise.resolve();
				flushSync();
				assert.equal(d.querySelector('p'), p);
				assert.equal(d.querySelector('p.error').textContent, query);
				assert.equal(d.querySelector('img'), null);
				assert.deepEqual(logs, ['onerror ' + query]);
				await unmount(exports);
			} finally {
				d.remove();
			}
		}
	}
});
