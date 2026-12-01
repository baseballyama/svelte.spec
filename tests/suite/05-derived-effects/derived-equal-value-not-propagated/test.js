import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.equality"],
	description: "When a derived is re-evaluated to a value strictly equal to its previous value, reactions that depend on it are not re-run",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, flushSync, logs }) {
		const button = target.querySelector('button');
		for (let i = 0; i < 5; i++) {
			button.click();
			flushSync();
		}
		assert.deepEqual(logs, ['large', false, 'large', true].reduce((acc, x, i, arr) => (i % 2 ? acc : [...acc, [arr[i], arr[i + 1]]]), []));
	}
});
