import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.let-conflict"],
	description: "A let: directive on a component whose content has a snippet with another name is accepted",
	kind: "compile",
	warnings: []
});
