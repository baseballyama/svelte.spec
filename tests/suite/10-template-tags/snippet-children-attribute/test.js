import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.children-attribute"],
	description: "When a component has both a children attribute and content, the attribute is the children prop",
	kind: "runtime",
	html: "<p>from attribute</p>"
});
