import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.stop-managed"],
	description: "A descendant stopping propagation skips managed listeners of the ancestor; a managed listener stopping propagation does not skip its siblings",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		assert.deepEqual(logs, ['descendant']);
		logs.length = 0;
		b.click();
		assert.deepEqual(logs, ['delegated', 'b first', 'b second']);
	}
});
