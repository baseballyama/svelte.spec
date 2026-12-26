import { defineTest } from '#harness';

export default defineTest({
	spec: ['untrack.inv.untracked', 'reactivity.version.derived-keeps-version'],
	description: 'An untracked read of an up-to-date derived has no effect; one of a stale derived updates the derived, so that an effect that depends on it can run again when the source gets its old value back',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [plain, read, fresh] = target.querySelectorAll('button');
		logs.length = 0;
		plain.click();
		flushSync();
		assert.deepEqual(logs, []);
		fresh.click();
		flushSync();
		assert.deepEqual(logs, []);
		read.click();
		flushSync();
		assert.deepEqual(logs, ['effect 1']);
	}
});
