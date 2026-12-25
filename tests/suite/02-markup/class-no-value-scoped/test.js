import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.static-empty', 'attr.class.server'],
	description: 'A class attribute without a value is an empty class attribute, also on an element with a scoping class or a class: directive',
	kind: 'runtime',
	// the harness removes the scoping class, and a class attribute that has no other class
	html: '<p>a</p><p class="x">b</p>'
});
