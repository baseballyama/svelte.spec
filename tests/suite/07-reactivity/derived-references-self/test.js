import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.self-reference'],
	description: 'In development mode, a derived that reads itself while it is being evaluated throws (the code is checked by derived-references-self-indirect; client and hydrate: the server render does not read the derived, and hydration creates the same reactions)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	test({ target, assert, logs }) {
		const [read, inc] = target.querySelectorAll('button');
		read.click();
		inc.click();
		read.click();
		assert.deepEqual(logs, ['value 0', 'threw true']);
	}
});
