import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-scope', 'scope.shadowing'],
	description: 'An each block context named $$props shadows the $$props of the instance in the body of the block, and not after it',
	kind: 'runtime',
	props: { a: 'instance' },
	html: '<p>instance inner</p> <p>instance</p>'
});
