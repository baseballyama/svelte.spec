import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.specifier', 'legacy.props.declare'],
	description: 'An export specifier whose exported name is a string literal declares a prop with that name',
	kind: 'runtime',
	html: '<p>passed</p>'
});
