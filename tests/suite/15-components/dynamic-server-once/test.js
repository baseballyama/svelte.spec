import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.server'],
	description: 'Server rendering evaluates the component name expression of a dynamic component element once',
	kind: 'ssr',
	html: '<p>a</p>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['eval']);
	}
});
