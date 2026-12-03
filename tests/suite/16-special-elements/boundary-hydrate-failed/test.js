import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.hydrate.failed', 'svelte-boundary.hydrate.failed-onerror'],
	description:
		'Hydrating a boundary whose server output is its failed snippet (rendered with transformError) adopts the failed snippet without evaluating the content, and calls onerror once, in a microtask, with the JSON round trip of the transformed value (hydrate only: the server render needs transformError)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const server_html = globalThis.__spec16_failed_html;
		delete globalThis.__spec16_failed_html;
		try {
			const d = document.createElement('div');
			d.innerHTML = server_html;
			document.body.appendChild(d);
			assert.htmlEqual(d.innerHTML, '<p>failed T bad</p><button>reset</button>');
			const p = d.querySelector('p');
			let calls = 0;
			const resets = {};
			const exports = hydrate(Child, {
				target: d,
				props: {
					check: () => {
						calls++;
						return 'ok';
					},
					record: (who, reset) => {
						resets[who] = reset;
					}
				}
			});
			assert.deepEqual(logs, []);
			assert.equal(typeof resets.failed, 'function');
			await Promise.resolve();
			// onerror has been called in a microtask, without a flush
			assert.deepEqual(logs, [['onerror', 'T bad', 'string', false, 'function']]);
			assert.equal(resets.onerror, resets.failed, 'onerror receives the reset function of the failed snippet');
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>failed T bad</p><button>reset</button>');
			assert.equal(d.querySelector('p'), p);
			assert.equal(calls, 0);
			assert.deepEqual(logs, [['onerror', 'T bad', 'string', false, 'function']]);
			await unmount(exports);
			d.remove();
		} finally {
			delete globalThis.__spec16_failed_html;
		}
	}
});
