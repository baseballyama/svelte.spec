import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.named', 'legacy.slot.attribute', 'legacy.slot.fallback', 'legacy.slot-attr.rendered'],
	description: 'An element with a slot attribute is rendered by the slot element of that name; other content goes to the default slot',
	kind: 'runtime',
	html: '<header><h1 slot="header">Title</h1></header><main>body</main><footer>no footer</footer>'
});
