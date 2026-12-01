import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.tdz'],
	description: 'A default value in the context pattern that refers to a binding declared later in the same pattern has no effect when it is not evaluated (see each-destructuring-default-tdz-dev for one that is evaluated)',
	kind: 'runtime',
	html: '<p>152</p>'
});
