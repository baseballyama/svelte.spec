import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.owned-derived.reconnect'],
	description: 'An owned effect that runs again when its derived is reconnected tracks the dependencies read by that run, so a later write re-runs it (after calling its teardown). Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>toggle</button><button>m</button><p>ab</p>',
	test({ assert, target, logs, flushSync }) {
		const [toggle, inc] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		inc.click();
		flushSync();
		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['with teardown m=1']);
		logs.length = 0;
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['teardown', 'with teardown m=2', 'without teardown m=2']);
	}
});
