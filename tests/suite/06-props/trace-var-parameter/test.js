import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.transparent'],
	description: 'A traced function whose body redeclares a parameter with var keeps the argument (expected failure in development mode: the reference moves the body into another function, where the variable is undefined)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true, dev: true },
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.equal(logs.at(-1), 'result 5');
	}
});
