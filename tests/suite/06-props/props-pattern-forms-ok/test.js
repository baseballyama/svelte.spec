import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.computed', 'props.early.nested'],
	description: 'Shorthand, renamed, defaulted, string-keyed, numeric-keyed and rest properties are accepted',
	kind: 'compile',
	warnings: []
});
