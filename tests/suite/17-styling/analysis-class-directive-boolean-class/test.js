import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.class-directive'],
	description: 'A class selector might match an element with the class: directive after a class attribute without a value',
	kind: 'compile',
	warnings: []
});
