import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.syntax', 'attr.syntax.separator'],
	description: 'An attach tag directly after a quoted attribute value is accepted',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p title="1"></p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['1']);
	}
});
