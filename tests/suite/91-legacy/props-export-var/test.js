import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.declare', 'legacy.props.specifier'],
	description: 'var declarations are exported as props like let declarations',
	kind: 'runtime',
	html: '<p>10 20</p>'
});
