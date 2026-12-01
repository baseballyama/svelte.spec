import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root.independent"],
	description: "An $effect.root created inside an effect is not destroyed when that effect re-runs",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [ba, bb] = target.querySelectorAll('button');
		ba.click();
		flushSync();
		logs.length = 0;
		bb.click();
		flushSync();
		assert.deepEqual(logs, ['root 0 sees 1', 'root 1 sees 1']);
	}
});
