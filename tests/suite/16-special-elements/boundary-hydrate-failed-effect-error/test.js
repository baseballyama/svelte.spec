import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.failed-effect-error', 'svelte-boundary.hydrate.failed'],
	description:
		'An exception of an effect in a failed snippet that was hydrated from the server output is handled by the boundary of the snippet, as after mount, and not by the enclosing one (hydrate only: the server render needs transformError)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, assert, document }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const server_html = globalThis.__spec16_failed_effect_html;
		delete globalThis.__spec16_failed_effect_html;
		const d = document.createElement('div');
		d.innerHTML = server_html;
		document.body.appendChild(d);
		assert.htmlEqual(d.innerHTML, '<p>failed T bad</p>');
		const calls = [];
		let thrown = false;
		const exports = hydrate(Child, {
			target: d,
			props: {
				check: () => 'ok',
				boom: () => {
					if (thrown) return;
					thrown = true;
					throw new Error('in snippet');
				},
				log: (call) => calls.push(call)
			}
		});
		try {
			flushSync();
			await Promise.resolve();
			flushSync();
			assert.equal(thrown, true);
			assert.deepEqual(calls, ['inner T bad', 'inner in snippet']);
			assert.htmlEqual(d.innerHTML, '<p>failed in snippet</p>');
		} finally {
			await unmount(exports);
			d.remove();
		}
	}
});
