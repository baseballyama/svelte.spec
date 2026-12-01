import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.hidden'],
	description: 'hidden keeps the value until-found and is otherwise serialized as a boolean attribute',
	kind: 'ssr',
	html: '<div hidden="until-found"></div><div hidden=""></div>'
});
