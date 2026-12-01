import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.create-bubbler'],
	description: 'createBubbler called outside component initialization throws lifecycle_outside_component',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: true },
	runtimeError: 'lifecycle_outside_component',
	test({ target }) {
		target.querySelector('button').click();
	}
});
