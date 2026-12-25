import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-cleared', 'reactivity.inv.teardown-once', 'reactivity.error.teardown'],
	description: 'A teardown that throws every time it is called, called because its effect is about to run again, is called once: the boundary handles its exception, and destroying the content does not call it again (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true, // the exception of the teardown leaves the flush of svelte 5.59.2, which leaves its batch behind (sec-annex-f-teardown-repeated)

	async test({ assert, target, flushSync, tick, logs }) {
		target.querySelector('button').click();
		flushSync();
		await tick();
		assert.deepEqual(logs, ['teardown', 'onerror boom']);
		assert.htmlEqual(target.innerHTML, '<p>failed</p><button>inc</button>');
	}
});
