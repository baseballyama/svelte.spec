import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.interop-snippet'],
	description: 'A snippet passed to a component fills the slot of the same name (children fills the default slot); it is called with the slot props object',
	kind: 'runtime',
	html: '<div>[1]</div><div>kids</div>'
});
