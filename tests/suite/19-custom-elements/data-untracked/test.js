import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.untracked"],
	description: "A setter called by the template runs outside any reaction: state it reads does not become a dependency (client only)",
	kind: 'runtime',
	modes: ['client'],

	async test({ assert, flushSync, logs, target, mode }) {
		const [inc, change] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		change.click();
		flushSync();
		assert.deepEqual(logs, ['set a 0 false', 'set b 1 false']);
	}
});
