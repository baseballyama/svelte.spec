import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.falsy'],
	description: 'A falsy tag value renders neither the element nor its content',
	kind: 'runtime',
	html: '<p>end</p>'
});
