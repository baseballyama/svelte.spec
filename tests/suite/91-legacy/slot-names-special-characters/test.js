import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.named', 'legacy.slot.attribute', 'legacy.slot-attr.rendered'],
	description: 'Slot names are arbitrary text: names that start with a digit, a hyphen or an underscore, or contain a character reference or a space, are matched exactly (ported from runtime-legacy/component-slot-names-sanitized)',
	kind: 'runtime',
	html: '<div><h1 slot="header1">1</h1><h2 slot="-header2_">2</h2><h3 slot="3header">3</h3><h4 slot="_header4">4</h4><h5 slot="header&amp;5">5</h5><h6 slot="a b">6</h6></div>'
});
