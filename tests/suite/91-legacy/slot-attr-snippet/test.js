import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement', 'legacy.slot-attr.early.static'],
	description: 'A text slot attribute on a direct child of a snippet block is an ordinary attribute (near miss of slot-attr-early-snippet-dynamic)',
	kind: 'ssr',
	html: '<span slot="a">x</span>'
});
