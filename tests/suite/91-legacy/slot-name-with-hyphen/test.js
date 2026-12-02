import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.named', 'legacy.slot.attribute'],
	description: 'Slot names may contain hyphens and non-ASCII characters (ported from runtime-legacy/component-slot-name-with-hyphen)',
	kind: 'runtime',
	html: '<div><p slot="foo-bar">Hello</p><p slot="ünï">World</p></div>'
});
