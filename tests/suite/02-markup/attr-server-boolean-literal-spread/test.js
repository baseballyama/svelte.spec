import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.boolean', 'attr.spread.boolean-string'],
	description: 'A boolean attribute whose value is the literal empty String is present on an element with a spread attribute',
	kind: 'runtime',
	html: '<button disabled="">a</button><button>b</button>'
});
