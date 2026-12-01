import { defineTest } from '#harness';

export default defineTest({
spec: ['source.script.static-attributes'],
	description: 'The value of a static attribute of the script element is text; the braces are not an expression tag',
	kind: 'runtime',
	html: '<p>1</p>'
});
