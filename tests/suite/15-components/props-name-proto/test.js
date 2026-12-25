import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.names', 'component.props.order'],
	description: 'An attribute named __proto__ is passed as a prop with that name, with and without a spread attribute',
	kind: 'runtime',
	html: '<p>id,__proto__|b</p><p>id,__proto__|b</p>'
});
