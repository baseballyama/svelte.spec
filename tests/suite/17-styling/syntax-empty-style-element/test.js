import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "An empty style element is a well-formed style sheet; the component renders nothing (ported from the reference test runtime-legacy/empty-style-block)",
	kind: 'runtime',
	html: '',
});
