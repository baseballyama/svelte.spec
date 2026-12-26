import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dollar-props', 'legacy.reactive.dependencies'],
	description: "A reactive statement that references $$props runs again when the value of any prop that the parent passes changes, one that references $$restProps when the value of a prop that $$restProps contains changes (client and hydrate: the updates are made by the client)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		logs.length = 0;
		a.click();
		flushSync();
		assert.deepEqual(logs, ['all 1']);
		logs.length = 0;
		b.click();
		flushSync();
		assert.equal(logs.includes('all 2'), true);
		assert.equal(logs.includes('rest 2'), true);
	}
});
