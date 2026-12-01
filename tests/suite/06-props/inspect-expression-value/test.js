import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.value'],
	description: 'In production mode, $inspect(...) used as an expression evaluates to undefined (proposed expected failure: the reference emits a syntactically invalid program)',
	kind: 'runtime',
	html: '<p>undefined</p>'
});
