import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.case"],
	description: "The property assigned on a custom element has the attribute name with its case preserved (client only)",
	kind: 'runtime',
	modes: ['client'],

	async test({ assert, flushSync, logs, target, mode }) {
		const el = target.querySelector('ce-t-data-case');
		assert.deepEqual(el.camelCase, { a: 1 });
		assert.deepEqual(el['kebab-Case'], { a: 1 });
		assert.equal(el.camelcase, undefined);
	}
});
