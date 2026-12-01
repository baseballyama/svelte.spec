import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.value', 'props.decl.rename'],
	description: 'Shorthand, renamed, string-keyed and numeric-keyed props read the values passed by the parent',
	kind: 'runtime',
	html: '<p>x 2 y one</p>'
});
