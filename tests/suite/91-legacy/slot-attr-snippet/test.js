import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'A text slot attribute on a direct child of a snippet block is an ordinary attribute',
	kind: 'ssr',
	html: '<span slot="a">x</span>'
});
