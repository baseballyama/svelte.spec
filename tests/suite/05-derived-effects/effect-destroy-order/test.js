import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.order","effect.nested.destroy"],
	description: "When a component is destroyed, nested effects are torn down before their parent, and siblings in creation order",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['a.1 teardown', 'a teardown', 'b teardown']);
	}
});
