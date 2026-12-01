import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.spread.evaluation"],
	description: "On an element with a spread attribute, handler expressions are evaluated with the other attributes, when the element is created",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync }) {
		const [button, next] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['make', 1]]);
		button.click();
		next.click();
		flushSync();
		assert.deepEqual(logs, [['make', 1], ['handler', 1], ['make', 2]]);
		button.click();
		assert.deepEqual(logs.at(-1), ['handler', 2]);
	}
});
