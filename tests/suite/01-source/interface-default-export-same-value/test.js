import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.interface.default-export'],
	description: 'The component is the same value for every import of the component module, from the same and from different modules',
	kind: 'runtime',
	html: '<output>true true true</output><p>child</p><p>child</p>'
});
