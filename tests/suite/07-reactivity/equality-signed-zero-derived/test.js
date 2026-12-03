import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.signed-zero-derived', 'reactivity.derived.memo', 'reactivity.version.derived-keeps-version'],
	description: 'A derived re-evaluated from +0 to -0 has not changed: it keeps the value +0 and the effects that read it do not re-run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [inc, read] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['effect false']);
		inc.click();
		flushSync();
		read.click();
		assert.deepEqual(logs, ['effect false', 'read false']);
	}
});
