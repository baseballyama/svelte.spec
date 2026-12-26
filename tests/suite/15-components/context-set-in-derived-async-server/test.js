import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.set.after-init'],
	description:
		'With experimental async enabled, setContext called by a derived that is evaluated during the initialization throws and sets nothing, also during server rendering',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<p>error first</p>'
});
