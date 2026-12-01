import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.path-order"],
	description: "Delegated handlers run from the target outwards, once each",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		target.querySelector('span').click();
		assert.deepEqual(logs, ['button', 'middle', 'outer']);
	}
});
