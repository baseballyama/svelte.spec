import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.named", "snippet.props.named-scope"],
	description: "Snippet blocks inside a component are passed as props; they are not visible outside the component element",
	kind: "runtime",
	html: "<table><thead><tr><th>n</th></tr></thead><tbody><tr><td>1</td></tr><tr><td>2</td></tr></tbody></table><p>undefined</p>"
});
