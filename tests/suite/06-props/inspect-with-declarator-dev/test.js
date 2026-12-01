import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.init', 'inspect.value'],
	description: 'In client development mode, the .with form used as a variable initializer calls the callback and evaluates to undefined (no server mode: server-side development mode has a separate defect, see the NOTE)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<p>undefined</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [['init', 0]]);
	}
});
