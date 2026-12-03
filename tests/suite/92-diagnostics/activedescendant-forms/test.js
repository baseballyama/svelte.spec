import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-activedescendant', 'a11y.supports-props.implicit', 'a11y.missing-attribute.href', 'a11y.noninteractive-tabindex'],
	description: 'aria-activedescendant is reported on an a without href (static) and with a dynamic value, not with a dynamic tabindex or on an a with href; a has the implicit role link, which does not support it',
	kind: 'compile-warning',
	warnings: ['a11y_aria_activedescendant_has_tabindex', 'a11y_aria_activedescendant_has_tabindex', 'a11y_role_supports_aria_props_implicit', 'a11y_role_supports_aria_props_implicit', 'a11y_missing_attribute', 'a11y_no_noninteractive_tabindex']
});
