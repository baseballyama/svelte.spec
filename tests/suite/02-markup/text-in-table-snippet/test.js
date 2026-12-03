import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.text-placement', 'html.placement.boundary'],
	description: 'Text in a snippet block declared inside a tr is not checked against the tr (snippet blocks end the walk)',
	kind: 'runtime',
	html: '<table><tbody><tr><td>Value: 1</td><td>Value: 2</td></tr></tbody></table>'
});
