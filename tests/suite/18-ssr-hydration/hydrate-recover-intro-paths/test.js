import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.recover-intro', 'api.hydrate.no-output', 'api.hydrate.user-exception'],
	description: 'When hydrate mounts the component because the target has no server output (empty, or foreign HTML) or because a user exception made hydration fail, intro transitions play only if the intro option of hydrate is true (hydrate only: tests crafted targets and hydrate failures)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document, logs, flushSync }) {
		const { hydrate, unmount, Self } = instance.api;
		const html = target.innerHTML;
		const cases = [
			{ name: 'empty', html: '', fail: 0 },
			{ name: 'foreign', html: '<p>hi</p>', fail: 0 },
			{ name: 'exception', html, fail: 1 }
		];
		try {
			for (const c of cases) {
				for (const intro of [undefined, false, true]) {
					logs.length = 0;
					const d = document.createElement('div');
					d.innerHTML = c.html;
					document.body.appendChild(d);
					globalThis.__ssr18_fail = c.fail;
					const exports = hydrate(Self, intro === undefined ? { target: d } : { target: d, intro });
					flushSync();
					assert.htmlEqual(d.innerHTML, '<p>hi</p>', c.name);
					assert.deepEqual(logs, intro ? ['transition'] : [], c.name + ' intro ' + intro);
					await unmount(exports);
					d.remove();
				}
			}
		} finally {
			delete globalThis.__ssr18_fail;
		}
	}
});
