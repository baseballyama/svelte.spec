import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.const-order', 'const.legacy-order', 'const.server'],
	description:
		'In an unmarked legacy component, a const tag that an earlier const tag references is evaluated before that tag, and so before a declaration tag that precedes it in the source (server only: on the client, the time at which a const tag is evaluated is not specified)',
	kind: 'runtime',
	modes: ['server'],
	html: '<p>abxb</p>',

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['b', 'a', 'x']);
	}
});
