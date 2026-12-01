import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax', 'component.instance.in-place'],
	description: 'A component element may be self-closing or have an end tag; each one renders the component in place, without a wrapper element',
	kind: 'runtime',
	html: '<p>child</p><p>child</p><p>child</p>'
});
