import { defineTest } from '#harness';

const html = '<p>before</p> <span>child</span> <button>0</button>';

export default defineTest({
	spec: ['api.hydrate.user-exception'],
	description: 'A user exception thrown by a template expression of a child component inside an if block during hydration makes hydrate (recover omitted or true) empty the target and mount the component, returning the exports of the mounted instance; if the mount throws too, hydrate throws that exception (hydrate only: tests hydrate failures)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const server = target.innerHTML;
		try {
			for (const options of [{}, { recover: true }]) {
				const d = document.createElement('div');
				d.innerHTML = server;
				document.body.appendChild(d);
				const p = d.querySelector('p');
				globalThis.__ssr18_fail = 1;
				const exports = hydrate(Self, { target: d, ...options });
				flushSync();
				assert.equal(globalThis.__ssr18_fail, 0);
				assert.htmlEqual(d.innerHTML, html);
				assert.notEqual(d.querySelector('p'), p);
				assert.equal(exports.paragraph(), d.querySelector('p'));
				d.querySelector('button').click();
				flushSync();
				assert.htmlEqual(d.innerHTML, '<p>before</p> <span>child</span> <button>1</button>');
				await unmount(exports);
				d.remove();
			}

			// the mount after the failed hydration throws too: hydrate throws that exception
			const d = document.createElement('div');
			d.innerHTML = server;
			globalThis.__ssr18_fail = 2;
			let error = null;
			try {
				hydrate(Self, { target: d });
			} catch (e) {
				error = e;
			}
			assert.equal(globalThis.__ssr18_fail, 0);
			assert.ok(error !== null && error === globalThis.__ssr18_error);

		} finally {
			delete globalThis.__ssr18_fail;
			delete globalThis.__ssr18_error;
		}
	}
});
