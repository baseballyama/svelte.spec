import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.spread'],
	description: 'Spreading null or undefined contributes no props',
	kind: 'runtime',
	html: '<p>[a=1][b=2]</p>'
});
