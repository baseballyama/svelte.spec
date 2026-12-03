import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.tdz'],
	description: 'In runes mode, a declaration tag that reads a later declaration tag of the same fragment throws a ReferenceError (client, caught by a boundary; server rendering throws, which decl-tdz-runes-server checks, so hydrate cannot start)',
	kind: 'runtime',
	modes: ['client'],
	html: '',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['ReferenceError']);
	}
});
