import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children-absent', 'component.props.children', 'snippet.props.children-whitespace'],
	description: 'A node that is passed to a named slot is not content of the children prop; one with slot="default" is',
	kind: 'runtime',
	html: '<i>false</i><i>false</i><i>true</i><i>true</i>'
});
