import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.options'],
	description: 'The transformError option of hydrate transforms an error caught by an error boundary during hydration before it reaches onerror and the failed snippet (hydrate only: the error is thrown only on the client)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>child</p>',
	async test({ target, instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const server_html = target.innerHTML;
		globalThis.__ssr18_side = 'client';
		try {
			for (const transform of [true, false]) {
				logs.length = 0;
				const d = document.createElement('div');
				d.innerHTML = server_html;
				document.body.appendChild(d);
				const options = { target: d };
				if (transform) options.transformError = (e) => 'T:' + e.message;
				const exports = hydrate(Self, options);
				flushSync();
				const shown = transform ? 'T:x' : 'Error: x';
				assert.htmlEqual(d.innerHTML, `<b>${shown}</b>`);
				assert.deepEqual(logs, ['onerror ' + shown]);
				await unmount(exports);
				d.remove();
			}
		} finally {
			delete globalThis.__ssr18_side;
		}
	}
});
