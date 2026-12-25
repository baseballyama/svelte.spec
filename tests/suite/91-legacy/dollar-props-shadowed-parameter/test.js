import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-scope', 'scope.shadowing'],
	description: 'A function parameter named $$props shadows the $$props of the instance in the function, in the instance script and in the template',
	kind: 'runtime',
	props: { a: 'instance' },
	html: '<p>instance script template instance</p>'
});
