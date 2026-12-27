import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.hydrate.failed-onerror'],
	description:
		'onerror of a boundary that is hydrated with its failed snippet is not called if the boundary is destroyed before that call, by unmount or because an enclosing boundary handles an exception; otherwise the next flushSync() calls it (hydrate only: the server render needs transformError)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, assert, document }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const server_html = globalThis.__spec16_failed_destroyed_html;
		delete globalThis.__spec16_failed_destroyed_html;

		const start = (late) => {
			const target = document.createElement('div');
			target.innerHTML = server_html;
			document.body.appendChild(target);
			const calls = [];
			const exports = hydrate(Child, {
				target,
				props: { check: () => 'ok', late, log: (call) => calls.push(call) }
			});
			assert.deepEqual(calls, []);
			return { target, calls, exports };
		};

		const kept = start(() => 'late');
		flushSync();
		assert.deepEqual(kept.calls, ['inner T bad']);
		await unmount(kept.exports);
		kept.target.remove();

		const unmounted = start(() => 'late');
		await unmount(unmounted.exports);
		flushSync();
		await Promise.resolve();
		assert.deepEqual(unmounted.calls, []);
		assert.htmlEqual(unmounted.target.innerHTML, '');
		unmounted.target.remove();

		const outer = start(() => {
			throw new Error('late');
		});
		flushSync();
		await Promise.resolve();
		assert.deepEqual(outer.calls, ['outer late']);
		assert.htmlEqual(outer.target.innerHTML, '<p>outer failed late</p>');
		await unmount(outer.exports);
		outer.target.remove();
	}
});
