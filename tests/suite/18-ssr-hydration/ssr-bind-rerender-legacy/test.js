import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.bind.rerender'],
	description: 'In legacy mode, when the parent binds an undefined variable to a child prop that has an initial value, the parent output reflects the child value, also before the component element (port of server-side-rendering/component-binding)',
	kind: 'runtime',
	html: '<p>before: child default</p> <span>child default</span> <p>after: child default</p>'
});
