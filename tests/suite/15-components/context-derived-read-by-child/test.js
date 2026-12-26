import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.in-reaction'],
	description:
		'A derived that a child reads first uses the context of the component that declares it, also during server rendering',
	kind: 'runtime',
	html: '<p>outer</p>'
});
