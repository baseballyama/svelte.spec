import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.name.capitalized'],
	description: 'A component name may start with any uppercase letter and contain $ and other identifier code points',
	kind: 'runtime',
	html: '<p>ü</p><p>ü</p>'
});
