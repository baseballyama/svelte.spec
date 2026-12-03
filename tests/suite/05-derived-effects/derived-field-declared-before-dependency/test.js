import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.class-field', 'derived.lazy'],
	description: 'A derived field may read a derived field declared after it: the expression is evaluated when the field is first read, after the instance is constructed (svelte sample class-state-derived-3)',
	kind: 'runtime',
	html: '<p>a 1</p><p>b 2</p><p>c 4</p>'
});
