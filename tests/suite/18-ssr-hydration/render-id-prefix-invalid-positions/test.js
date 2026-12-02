import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.id-prefix-invalid'],
	description: 'An idPrefix fails wherever it contains --: at the start, at the end, in the middle, and as part of a longer run of hyphens (each case throws; the code is checked on the last one, which has three hyphens); prefixes with separated single hyphens are accepted',
	kind: 'runtime',
	modes: ['server'],
	runtimeError: 'invalid_id_prefix',
	testServer({ module, assert }) {
		for (const prefix of ['-', 'a-b-c', '-a-', 'a-']) {
			assert.equal(module.run(prefix), 'ok', prefix);
		}
		let last;
		for (const prefix of ['--', '--a', 'a--', 'a--b', '-a--', 'a---b']) {
			last = module.run(prefix);
			assert.notEqual(last, 'ok', prefix);
		}
		throw last;
	}
});
