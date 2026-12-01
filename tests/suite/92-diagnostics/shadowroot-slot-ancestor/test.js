import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-parent'],
	description: 'A slot inside a declarative shadow root template is a regular element and is the closest element ancestor',
	kind: 'compile-warning',
	warnings: ['a11y_figcaption_parent']
});
