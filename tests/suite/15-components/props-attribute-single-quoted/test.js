import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.attribute-value'],
	description: 'A text attribute value is passed as its decoded text: a double quote inside a single-quoted value and a character reference are passed as the characters themselves (ported from runtime-runes/component-prop-unescaped)',
	kind: 'runtime',
	html: `<p>"|'"</p>`
});
