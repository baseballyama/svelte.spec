import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.quoted-expression', 'attr.class.server'],
	description: 'ToClassAttribute converts an object with the default hint (valueOf before toString), on the client and on the server',
	kind: 'runtime',
	html: '<div class="v"></div>'
});
