import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.move'],
	description: 'Moving an element synchronously to another parent keeps its instance and state (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs }) {
		const a = document.createElement('div');
		const b = document.createElement('div');
		document.body.append(a, b);
		const el = document.createElement('ce-t-move');
		a.append(el);
		await Promise.resolve();
		flushSync();
		el.shadowRoot.querySelector('button').click();
		flushSync();
		b.append(el);
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<button>1</button>');
		assert.deepEqual(logs, ['init']);
		a.remove();
		b.remove();
	}
});
