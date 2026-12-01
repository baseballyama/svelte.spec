import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.precedence'],
	description: 'A bind: directive on a component takes precedence over spread attributes, whatever their order',
	kind: 'runtime',
	html: '<p>bound</p><p>bound</p>'
});
