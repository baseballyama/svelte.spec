import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.no-implicit-close'],
	description: 'The end tag of a component element implicitly closes a regular element left open inside its content (with the element_implicitly_closed warning)',
	kind: 'runtime',
	warnings: ['element_implicitly_closed'],
	html: '<section><div>text</div></section>'
});
