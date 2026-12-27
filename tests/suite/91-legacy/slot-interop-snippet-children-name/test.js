import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.interop-snippet'],
	description: 'A snippet block named children fills the default slot and not a slot named children',
	kind: 'runtime',
	html: '<div>fallback</div><div>kids</div>'
});
