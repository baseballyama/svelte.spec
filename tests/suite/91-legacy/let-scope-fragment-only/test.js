import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.named-slot'],
	description: 'A let: directive on svelte:fragment with a slot attribute shadows an outer binding of the same name inside the fragment only',
	kind: 'runtime',
	html: '<span>2</span><p>outer</p>'
});
