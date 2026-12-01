import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.fallback'],
	description: 'The content of a slot element is rendered when the parent passes no content for the slot; white space and comments are not content',
	kind: 'runtime',
	html: '<div>fallback</div><div>fallback</div><div>fallback</div><div>given</div>'
});
