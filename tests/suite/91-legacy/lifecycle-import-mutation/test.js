import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.update-signals', 'legacy.state.import-mutation'],
	description:
		'A mutation of an import updates the template but does not run beforeUpdate and afterUpdate callbacks, because an import is not legacy state; a mutation of legacy state runs them',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [imported, local] = target.querySelectorAll('button');
		flushSync();
		logs.length = 0;
		imported.click();
		flushSync();
		assert.equal(imported.textContent, '2');
		assert.deepEqual(logs, []);
		local.click();
		flushSync();
		assert.equal(local.textContent, '2');
		assert.deepEqual(logs, ['before', 'after']);
	}
});
