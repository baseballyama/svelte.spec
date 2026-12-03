import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.equality-array-methods-range'],
	description:
		'In development mode, indexOf with a negative fromIndex scans from index 0 (so it finds the proxy at index 0, which the native search from index 1 skips, and warns), and lastIndexOf with a negative fromIndex scans no index (no warning) (client only)',
	kind: 'runtime',
	modes: ['client'],
	level: 'diagnostic',
	compileOptions: { dev: true },
	runtimeWarnings: ['state_proxy_equality_mismatch'],

	test({ target, assert, flushSync, logs, warnings }) {
		const [indexOf, lastIndexOf] = target.querySelectorAll('button');
		indexOf.click();
		flushSync();
		assert.equal(warnings.length, 1);
		lastIndexOf.click();
		flushSync();
		assert.equal(warnings.length, 1);
		assert.deepEqual(logs, [-1, -1]);
	}
});
