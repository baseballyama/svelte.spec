import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.equality-array-methods-range"],
	description: "In development mode, includes checks every element for a proxy of the searched value regardless of fromIndex, indexOf only from fromIndex, lastIndexOf from 0 to fromIndex (client only)",
	kind: 'runtime',
	modes: ['client'],
	level: 'diagnostic',
	compileOptions: { dev: true },
	runtimeWarnings: ['state_proxy_equality_mismatch', 'state_proxy_equality_mismatch'],

	test({ target, assert, flushSync, logs, warnings }) {
		const [indexOf, includes, lastIndexOf] = target.querySelectorAll('button');
		indexOf.click();
		flushSync();
		assert.equal(warnings.length, 0);
		includes.click();
		flushSync();
		assert.equal(warnings.length, 1);
		lastIndexOf.click();
		flushSync();
		assert.equal(warnings.length, 2);
		assert.deepEqual(logs, [-1, false, -1]);
	}
});
