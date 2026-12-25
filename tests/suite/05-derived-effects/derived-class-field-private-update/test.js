import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.class-field.override', 'derived.server.override', 'derived.override.update'],
	description: 'An update expression on a private derived field overrides its value (expected failure on the server: the reference generates this.#double()++, which throws a ReferenceError)',
	kind: 'runtime',
	html: '<p>2 3</p>'
});
