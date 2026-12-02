import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.default'],
	description: 'A let: directive for a slot prop that the slot element does not provide gives undefined (ported from runtime-legacy/component-slot-let-missing-prop)',
	kind: 'runtime',
	html: '<p></p><span>undefined</span>'
});
