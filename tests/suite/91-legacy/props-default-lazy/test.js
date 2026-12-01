import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.default-lazy'],
	description: 'The default value of a prop is evaluated only if the prop is undefined when the component is initialized, and only once',
	kind: 'runtime',
	html: '<p>given default</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['default evaluated']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['default evaluated']);
	}
});
