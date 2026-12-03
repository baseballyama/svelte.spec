import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.inert'],
	description: 'Reading a derived whose owner effect was destroyed, after its dependencies changed, returns its last value and (in development mode) warns derived_inert (client and hydrate: the server destroys no effects and runs no handlers)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['derived_inert'],
	test({ target, assert, flushSync, logs }) {
		const [hide, inc, read] = target.querySelectorAll('button');
		read.click();
		hide.click();
		flushSync();
		read.click();
		inc.click();
		flushSync();
		read.click();
		assert.deepEqual(logs, ['read 2', 'read 2', 'read 2']);
	}
});
