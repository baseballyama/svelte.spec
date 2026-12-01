import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.precedence'],
	description: 'A bind: directive takes precedence over spreads, wherever it appears among the attributes',
	kind: 'runtime',
	html: '<p>bound spread</p>'
});
