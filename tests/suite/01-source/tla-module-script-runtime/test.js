import { defineTest } from '#harness';

export default defineTest({
spec: ['source.tla.module-script'],
	description: 'The component module waits for top-level await in the module script',
	kind: 'runtime',
	html: '<p>42</p>'
});
