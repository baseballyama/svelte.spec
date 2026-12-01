import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.create.key'],
	description: 'Each call of createContext uses a new key, distinct from every other key; a context set to undefined counts as set',
	kind: 'runtime',
	html: '<p>true undefined false true</p>'
});
