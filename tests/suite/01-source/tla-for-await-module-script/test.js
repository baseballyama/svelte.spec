import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.tla.for-await', 'source.tla.module-script', 'mode.for-await'],
	description: 'Near miss: for await at the top level of the module script is accepted without experimental.async, and the module waits for it',
	kind: 'runtime',
	html: '<p>3</p>'
});
