import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.static-empty', 'attr.class.svg', 'attr.class.nullish'],
	description: 'class="" produces no class attribute on an SVG element either, while class without a value produces an empty one',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<svg><g></g><g class=""></g><g></g></svg>'
});
