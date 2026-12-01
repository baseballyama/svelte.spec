import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children-absent', 'component.props.children'],
	description: 'U+00A0 (written as a character reference) is content and produces a children prop; a decoded U+0020 is white space and does not',
	kind: 'runtime',
	html: '<div>function[ ]</div><div>undefined[]</div>'
});
