import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.merge', 'attr.class.static-empty', 'attr.class.falsy-primitive'],
	description: 'On an element with a spread attribute, an attribute without a value has the value true, also class (without a spread attribute both are empty)',
	kind: 'runtime',
	html: '<p data-x="true" class="true">a</p><p data-x="" class="">b</p>'
});
