import { defineTest } from '#harness';

export default defineTest({
	spec: ['class.shorthand', 'class.server'],
	description: 'A shorthand class: directive whose name is a derived uses the value of the derived on an element with a spread attribute; the derived is false, so the class is absent (expected failure in server mode: the reference tests the getter function of the derived, which is truthy)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p class="x" id="a">a</p>'
});
