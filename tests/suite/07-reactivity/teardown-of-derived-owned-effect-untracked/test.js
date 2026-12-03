import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.teardown-untracked', 'reactivity.derived.owned-effects', 'untrack.inv.untracked'],
	description: 'The teardown of an effect owned by a derived runs when the derived is re-evaluated while an effect reads it; what the teardown reads does not become a dependency of that effect or of the derived',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [n, x] = target.querySelectorAll('button');
		n.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['reader 0', 'teardown 0', 'reader 1']);
		x.click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
