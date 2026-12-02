import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slots-object'],
	description: '$$slots has a property for each slot filled by svelte:fragment, a component or an element with a slot attribute, and none for slots that are not filled',
	kind: 'runtime',
	html: '<p>a,b,c</p><p></p><p>default</p>'
});
