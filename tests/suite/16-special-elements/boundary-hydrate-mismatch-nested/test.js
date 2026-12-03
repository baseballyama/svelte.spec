import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.hydrate.mismatch'],
	description:
		'Hydrating nested boundaries (both with onerror and a failed snippet) whose server output has an extra element before the inner boundary: neither boundary handles the difference, onerror is not called and the content, not a failed snippet, is shown (as sveltejs/svelte hydration/boundary-nested-extra-node, issue sveltejs/svelte#18924; hydrate only: the test alters the server output of a child component)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	// hydrate-mode warnings are checked in test(), at the reference level only
	runtimeWarnings: { client: [] },
	async test({ instance, assert, document, logs, warnings, level }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const server_html = globalThis.__spec16_mismatch_nested;
		delete globalThis.__spec16_mismatch_nested;

		const d = document.createElement('div');
		d.innerHTML = server_html;
		document.body.appendChild(d);
		const div = d.querySelector('div');
		div.insertBefore(document.createElement('span'), div.firstChild);

		const exports = hydrate(Child, { target: d });
		flushSync();
		await Promise.resolve();
		flushSync();

		assert.equal(d.textContent.includes('failed'), false);
		assert.equal(d.querySelector('div p').textContent, 'inner');
		assert.deepEqual(logs, []);
		// Which differences are detected as a mismatch is implementation-defined (sec-hydration-mismatch).
		if (level === 'reference') {
			assert.htmlEqual(d.innerHTML, '<div><p>inner</p></div>');
			assert.deepEqual(warnings, ['hydration_mismatch']);
		}

		await unmount(exports);
		d.remove();
	}
});
