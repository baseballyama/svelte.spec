import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.snippet-conflict'],
	description: 'A text node containing U+00A0 is content that produces a children prop, so it conflicts with a children snippet block (proposed expected failure: the reference trims all ECMAScript white space and then silently replaces the snippet with the content)',
	kind: 'compile-error',
	error: { code: 'snippet_conflict' }
});
