import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.early.attribute'],
	description: 'Attributes of svelte:fragment other than slot are accepted and have no effect',
	kind: 'runtime',
	html: '<b>x</b>'
});
