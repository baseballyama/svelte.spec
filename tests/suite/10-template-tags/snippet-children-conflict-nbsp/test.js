import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict", "snippet.props.children-override"],
	description: "Content consisting of &nbsp; next to a children snippet is not a snippet_conflict; the content is passed as the children prop instead of the snippet",
	kind: "runtime",
	html: "<p>[&nbsp;]</p>"
});
