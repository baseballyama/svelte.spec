import { defineTest } from '#harness';

export default defineTest({
spec: ['options.element.no-output'],
	description: '<svelte:options> renders nothing',
	kind: 'runtime',
	html: '<p>a</p>'
});
