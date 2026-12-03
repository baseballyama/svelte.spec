import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax', 'component.syntax.end-tag'],
	description: 'Nested component elements with the same name are each closed by their own end tag, innermost first',
	kind: 'runtime',
	html: '<div><div><div>x</div></div>y</div>'
});
