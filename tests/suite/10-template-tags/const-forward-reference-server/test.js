import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.forward-reference-runes', 'const.server'],
	description: 'In runes mode, server rendering of a const tag that reads a later const tag of the same fragment throws a ReferenceError',
	kind: 'ssr',
	html: '<p>ReferenceError</p>'
});
