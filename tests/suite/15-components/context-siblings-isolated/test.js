import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.set.no-effect-on-ancestors'],
	description: 'Context set by a component is not visible to its parent or to its siblings',
	kind: 'runtime',
	html: '<p>none</p><span>none</span>'
});
