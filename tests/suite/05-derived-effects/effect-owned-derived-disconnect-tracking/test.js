import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.owned-derived.disconnect', 'effect.owned-derived.disconnect.no-teardown'],
	description: 'While its derived is disconnected, an owned effect whose teardown was called does not run when a dependency changes, and an owned effect without a teardown keeps tracking its dependencies and runs. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>toggle</button><button>m</button><p>ab</p>',
	test({ assert, target, logs, flushSync }) {
		const [toggle, inc] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['with teardown m=0', 'without teardown m=0']);
		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['teardown']);
		logs.length = 0;
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['without teardown m=1']);
	}
});
