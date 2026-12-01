import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.assignment-value-stale-statement"],
	description: "Assignments whose value is not used, and event handler arrow bodies, do not warn",
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		const [reset, other] = target.querySelectorAll('button');
		reset.click();
		other.click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '{"items":[],"other":{"a":1}}');
	}
});
