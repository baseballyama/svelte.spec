import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.default-value', 'attr.server.spread'],
	description: 'With spread attributes, server rendering outputs defaultValue as value and defaultChecked as checked on an input, unless the merged object also has value (checked), in any case',
	kind: 'ssr',
	html: '<input value="a"> <input type="checkbox" checked=""> <input value="b"> <input value=""> <input value="">'
});
