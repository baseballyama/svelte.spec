import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.hydrate.mismatch'],
	description:
		'Hydrating server output that the HTML parser restructured (a p element inside a p element) inside a boundary with onerror and a failed snippet: the boundary does not handle the hydration mismatch, onerror is not called and the content, not the failed snippet, is shown, whether the implementation repairs the difference or detects a mismatch and recovers by mounting (as sveltejs/svelte hydration/boundary-mismatch-recovery)',
	kind: 'runtime',
	html: '<p><p>Valid HTML fragment</p></p>',
	// Which structural differences are detected as a hydration mismatch is implementation-defined
	// (sec-hydration-mismatch), so the hydrate-mode warning is checked only at the reference level.
	runtimeWarnings: { client: [] },
	async test({ target, assert, logs, flushSync, warnings, mode, level }) {
		if (mode === 'hydrate' && level === 'reference') assert.deepEqual(warnings, ['hydration_mismatch']);
		await Promise.resolve();
		flushSync();
		assert.equal(target.textContent.includes('boundary fallback'), false);
		assert.equal(target.textContent.trim(), 'Valid HTML fragment');
		assert.deepEqual(logs, []);
	}
});
