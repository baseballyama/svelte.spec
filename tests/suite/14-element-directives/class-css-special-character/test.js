import { defineTest } from '#harness';

export default defineTest({
	spec: ['class.css', 'class.name.verbatim'],
	description: 'A class: directive whose class name contains : makes the escaped class selector for that name used',
	kind: 'compile',
	warnings: []
});
