import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.attribute-value', 'component.props.quoted-single-expression', 'component.props.order'],
	description: 'Attribute values become prop values: text as a string, a valueless attribute as true, an expression as its value, a mix of text and expressions as a string (null and undefined chunks as empty strings, character references decoded); a quoted single expression passes its value unconverted',
	kind: 'runtime',
	warnings: ['attribute_quoted'],
	html:
		'<p>a="text"</p><p>b=boolean:true</p><p>c=""</p><p>d=number:42</p><p>e=number:7</p>' +
		'<p>f="x1y"</p><p>g=object:OBJ</p><p>h=""</p><p>i="&amp;&lt;"</p><p>j=object:null</p>'
});
