import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.interop-snippet'],
	description: 'A snippet passed as an attribute does not fill a slot: only snippet blocks that are children of the component element do',
	kind: 'runtime',
	html: '<div>fallback</div>'
});
