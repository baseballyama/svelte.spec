import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.no-flush'],
	description: 'Creating the hosted instance evaluates its script and template but does not flush; effects and onMount callbacks run at the next flush (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs }) {
		const el = document.createElement('ce-t-no-flush');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>content</p>');
		assert.deepEqual(logs, ['init']);
		flushSync();
		assert.deepEqual(logs, ['init', 'mount', 'effect']);
		el.remove();
	}
});
