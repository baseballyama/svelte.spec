import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props', 'legacy.props.rest-props'],
	description: '$$props and $$restProps list their own keys in the order of the props object (order of first occurrence across attributes and spreads), $$restProps leaving out the declared prop',
	kind: 'runtime',
	html: '<p>y,z,b,m,a</p><p>y,z,m,a</p>'
});
