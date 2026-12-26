import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attr.quoted', 'attr.warning.quoted'],
	description:
		'A quoted handler expression on a custom element is accepted like the unquoted form, apart from the warning attribute_quoted; on another regular element there is no warning',
	kind: 'compile-warning',
	warnings: ['attribute_quoted']
});
