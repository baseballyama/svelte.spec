import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.sequence', 'const.syntax'],
	description: 'A parenthesized sequence is accepted as the initializer after a type annotation',
	kind: 'runtime',
	html: '2'
});
