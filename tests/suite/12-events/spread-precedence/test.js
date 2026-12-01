import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.spread.precedence"],
	description: "The last of several same-named event attributes and spread properties wins",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		b.click();
		assert.deepEqual(logs, ['spread', 'attribute']);
	}
});
