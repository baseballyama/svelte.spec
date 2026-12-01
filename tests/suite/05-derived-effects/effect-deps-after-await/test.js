import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.deps.sync"],
	description: "Values read by an effect after an await are not dependencies",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ assert, target, logs, flushSync }) {
		const [ba, bb] = target.querySelectorAll('button');
		await new Promise((r) => setTimeout(r, 0));
		bb.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		ba.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(logs, [[0, 0], [1, 1]]);
	}
});
