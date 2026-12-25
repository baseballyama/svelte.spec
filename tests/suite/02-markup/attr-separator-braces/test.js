import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.syntax.separator'],
	description: 'Attributes without white space after a shorthand attribute, a spread attribute and a quoted value',
	kind: 'runtime',
	html: '<p title="1" id="y"></p><p lang="en" id="y" title="1"></p>'
});
