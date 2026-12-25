import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.null'],
	description: 'Parentheses around the null value of the customElement attribute are ignored: the component is an ordinary component',
	kind: 'runtime',
	html: '<p>a</p>'
});
