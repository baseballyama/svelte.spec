import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.spread', 'component.props.snippets', 'component.props.children-absent'],
	description: 'The in operator on the props object is true for a name provided by an attribute, a spread property or a snippet block, even when its value is undefined, and false otherwise (a null spread contributes nothing, and there is no children prop)',
	kind: 'runtime',
	html: '<p>true true true false false</p>'
});
