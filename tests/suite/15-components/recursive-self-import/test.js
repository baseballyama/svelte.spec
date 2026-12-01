import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.recursive'],
	description: 'A component can render itself by importing its own module',
	kind: 'runtime',
	html: '<span>0</span><span>1</span><span>2</span>'
});
