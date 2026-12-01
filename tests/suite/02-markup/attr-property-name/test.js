import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.warning.property-name"],
	description: "`className` and `htmlFor` warn",
	kind: "compile-warning",
	warnings: ["attribute_invalid_property_name","attribute_invalid_property_name","a11y_label_has_associated_control"]
});
