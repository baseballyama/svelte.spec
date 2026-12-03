import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.let-conflict"],
	description: "A let: directive with a value (let:item={x}) on a component whose content has a children snippet is rejected (ported from compiler-errors/let-directive-children-snippet-expression)",
	kind: 'compile-error',
	error: { code: 'let_directive_snippet_conflict' }
});
