import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement', 'legacy.slot-attr.rendered'],
	description: 'When a custom element inside a component element is the nearest owner, a text slot attribute in it is an ordinary attribute: the custom element is default slot content and the named slot keeps its fallback (an implementation that picks the outermost owner would reject it)',
	kind: 'runtime',
	html: '<div><my-el><span slot="a">x</span></my-el></div><p>fallback</p>'
});
