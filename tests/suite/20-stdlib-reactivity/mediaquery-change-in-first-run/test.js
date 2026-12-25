import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.mediaquery.reactive', 'reactivity.inv.no-lost-updates'],
	description: 'An effect whose first run reads current and then makes the media query list fire change runs again (client only: effects do not run on the server)',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],
	test({ module, assert, window, flushSync }) {
		const log = [];
		const stop = module.run(log);
		flushSync();
		window.__specMedia.set('(min-width: 13px)', false);
		stop();
		assert.deepEqual(log, [false, true]);
	}
});
