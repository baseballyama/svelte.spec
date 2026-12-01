import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.shadowroot'],
	description: 'A slot element inside a declarative shadow root template is a regular element, not a slot',
	kind: 'ssr',
	html: '<template shadowrootmode="open"><slot name="x"></slot></template>'
});
