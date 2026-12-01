import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props', 'legacy.props.rest-props'],
	description: '$$props and $$restProps do not contain the slots, the children content or the event listeners',
	kind: 'runtime',
	html: '<p>a|a</p>'
});
