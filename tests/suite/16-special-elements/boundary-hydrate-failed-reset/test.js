import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.hydrate.failed-reset'],
	description:
		'The reset function given to a failed snippet that was hydrated from the server output creates the content of the boundary (hydrate only: the server render needs transformError)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const server_html = globalThis.__spec16_failed_reset_html;
		delete globalThis.__spec16_failed_reset_html;
		const d = document.createElement('div');
		d.innerHTML = server_html;
		document.body.appendChild(d);
		const exports = hydrate(Child, { target: d, props: { check: () => 'ok' } });
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p>failed T bad</p><button>reset</button>');
		assert.deepEqual(logs, ['onerror T bad']);
		d.querySelector('button').click();
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p>ok</p>');
		assert.deepEqual(logs, ['onerror T bad']);
		await unmount(exports);
		d.remove();
	}
});
