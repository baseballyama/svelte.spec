import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.user-exception'],
	description: 'A user exception during hydration makes hydrate empty the target and mount the component, and returns the exports of the mounted instance; if mounting throws, hydrate throws (hydrate only: tests hydrate failures)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const html = target.innerHTML;
		logs.length = 0;

		const d = document.createElement('div');
		d.innerHTML = '<span>before</span>' + html;
		document.body.appendChild(d);
		const p = d.querySelector('p');
		globalThis.__ssr18_fail = 1;
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p>ok</p>');
		assert.notEqual(d.querySelector('p'), p);
		assert.deepEqual(logs, ['script']);
		assert.equal(exports.paragraph(), d.querySelector('p'));
		await unmount(exports);

		d.innerHTML = html;
		globalThis.__ssr18_fail = 2;
		let error = null;
		try {
			hydrate(Self, { target: d });
		} catch (e) {
			error = e;
		}
		globalThis.__ssr18_fail = 0;
		// the exception of the mount (the second throw), not a wrapper of it; messages are not compared
		assert.ok(error !== null && error === globalThis.__ssr18_error);
		delete globalThis.__ssr18_error;
		d.remove();
	}
});
