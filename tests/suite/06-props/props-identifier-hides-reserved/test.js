import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.identifier.contents'],
	description: 'Implementation-reserved properties (such as those carrying named slot content) are not exposed by the identifier-form props object (ported from runtime-runes/props-and-slots)',
	kind: 'runtime',
	html: '<p>a,onclick</p>'
});
