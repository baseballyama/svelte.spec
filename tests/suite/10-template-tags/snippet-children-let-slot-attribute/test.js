import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.let-conflict"],
	description: "A let: directive on a component that has a slot attribute is accepted even if its content has a children snippet",
	kind: "compile",
	warnings: []
});
