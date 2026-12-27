import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.nullish-removed'],
	description: 'A spread value that is null gives a progress element no value attribute, so it is indeterminate',
	kind: 'runtime',
	html: '<progress></progress><progress></progress>'
});
