import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.effective', 'a11y.supports-props.explicit'],
	description: 'An unlowercased whole value ("WIDGET") is not an ARIA role, so the supported properties are not checked (contrast supports-props-abstract, where role="widget" is)',
	kind: 'compile-warning',
	warnings: ['a11y_no_abstract_role']
});
