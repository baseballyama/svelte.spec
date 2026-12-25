import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.value-pattern'],
	description: 'A default value of the value pattern that refers to a binding declared later in the same pattern has no effect when it is not evaluated, and a function in it can refer to the binding',
	kind: 'runtime',
	html: '<p>152</p><p>122</p>'
});
