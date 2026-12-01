import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.quoted-expression', 'attr.class.array', 'attr.class.server'],
	description: 'A quoted single expression class value is converted to a String without clsx; the unquoted form uses clsx',
	kind: 'runtime',
	html: '<div class="a,[object Object]"></div> <div class="a b"></div> <div class="[object Object]"></div>'
});
