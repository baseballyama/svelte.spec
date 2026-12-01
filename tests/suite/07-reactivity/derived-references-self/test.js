import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.self-reference'],
	description: 'In development mode, a derived that reads itself while it is being evaluated throws derived_references_self (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	test({ target, assert, logs }) {
		const [read, inc] = target.querySelectorAll('button');
		read.click();
		inc.click();
		read.click();
		assert.deepEqual(logs, ['value 0', 'derived_references_self']);
	}
});
