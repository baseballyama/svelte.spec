import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.error-value', 'reactivity.derived.self-reference'],
	description: 'In development mode, the exception of a derived that reads itself is the value of the derived: a second read outside a reaction throws the same exception (client: the memoization of deriveds outside reactions is specified for the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	level: 'diagnostic',
	test({ module, assert }) {
		const read = () => {
			try {
				return module.get();
			} catch (e) {
				return e;
			}
		};
		const first = read();
		assert.match(first.message, /derived_references_self/);
		assert.equal(read(), first);
	}
});
