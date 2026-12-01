import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.value'],
	description: 'In runes mode, a function in a const tag initializer can call itself through the binding of the const tag (expected failure: the reference client reads an internal object instead of the function)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p>7</p>'
});
