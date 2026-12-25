import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'svelte:component and svelte:self with a slot attribute, static or dynamic, that are not direct children of a component element are accepted; the attribute is only a prop',
	kind: 'runtime',
	html: '<b>a</b> <div><b>dyn</b></div>'
});
