import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-scope', 'scope.shadowing'],
	description: 'A snippet parameter named $$props shadows the $$props of the instance in the snippet',
	kind: 'runtime',
	props: { a: 'instance' },
	html: '<p>inner</p> <p>instance</p>'
});
