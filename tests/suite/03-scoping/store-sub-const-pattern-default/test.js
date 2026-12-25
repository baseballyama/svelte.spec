import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.declared-store', 'store.sub.server'],
	description: 'A store subscription in a default value of the pattern of a const tag',
	kind: 'runtime',
	html: '<p>H</p>'
});
