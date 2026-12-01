import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.hashes'],
	description: 'The hashes.script property of a render result read synchronously is an empty list (the reference returns an empty string, a defect)',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert }) {
		const hashes = module.hashes();
		assert.ok(Array.isArray(hashes.script), `expected a list, got ${JSON.stringify(hashes.script)}`);
		assert.equal(hashes.script.length, 0);
	}
});
