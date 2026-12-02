import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.no-other-warnings'],
	description: 'A runtime warning with a code defined by this document is not emitted where its condition does not apply (the snapshot is cloneable)',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	html: '<p>x</p>',
	runtimeWarnings: []
});
