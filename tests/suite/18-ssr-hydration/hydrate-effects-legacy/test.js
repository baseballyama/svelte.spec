import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.effects'],
	description: 'In a legacy-mode component, hydrate runs synchronously exactly what mount runs synchronously (the instance script and the initial reactive statements), and actions, onMount and afterUpdate run at the next flush with the adopted element (the action receives the element present before hydrate, compared by identity), in the same order as after mount (hydrate only: compares hydrate with mount)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	async test({ target, assert, logs, instance, document }) {
		const { hydrate, mount, unmount, flushSync, Self } = instance.api;
		const html = target.innerHTML;

		const m = document.createElement('div');
		document.body.appendChild(m);
		logs.length = 0;
		const mounted = mount(Self, { target: m });
		const mount_sync = [...logs];
		flushSync();
		const mount_all = [...logs];
		await unmount(mounted);
		m.remove();
		assert.deepEqual(mount_sync, ['script', 'reactive 1']);
		assert.deepEqual(mount_all.slice(2).sort(), ['action false', 'afterUpdate', 'mount true']);

		const d = document.createElement('div');
		d.innerHTML = html;
		document.body.appendChild(d);
		const p = d.querySelector('p');
		logs.length = 0;
		// the action logs whether it received this element, the one present before hydrate
		globalThis.__ssr18_adopted = p;
		try {
			const exports = hydrate(Self, { target: d });
			assert.deepEqual(logs, mount_sync);
			flushSync();
			assert.deepEqual(logs, mount_all.map((l) => (l === 'action false' ? 'action true' : l)));
			assert.ok(exports.api.getP() === p);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_adopted;
			d.remove();
		}
	}
});
