import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.bind.rerender'],
	description: 'In legacy mode, when the parent binds an undefined variable to a child prop of another name that has an initial value, the parent output reflects the child value before and after the component element, and a parent variable with the name of the prop is not affected (port of server-side-rendering/component-binding-renamed)',
	kind: 'runtime',
	html: '<p>unrelated child default</p> <span>child default</span> <p>unrelated child default</p>'
});
