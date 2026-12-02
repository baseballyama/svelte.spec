import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.self-reference'],
	description: 'In dev mode, a derived that reads itself through another derived throws derived_references_self when it is read; an earlier evaluation that does not reach the cycle succeeds (client and hydrate: the error is raised by an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'derived_references_self',
	test({ assert, target, logs }) {
		const [inc, read] = target.querySelectorAll('button');
		read.click();
		assert.deepEqual(logs, [1]);
		inc.click();
		read.click();
	}
});
