import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.bind.rerender'],
	description: 'When a child assigns a bound variable during rendering, the parent output reflects the value, also before the component element',
	kind: 'runtime',
	html: '<p>before: set by child</p> <span>set by child</span> <p>after: set by child</p>'
});
