import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.name.capitalized'],
	description: 'A component name may contain $ (also as its last code point), and a component module file name made of $ characters has no special meaning (ported from runtime-runes/component-name-dollar)',
	kind: 'runtime',
	html: '<p>a</p><p>b</p><p>c</p><p>c</p>'
});
