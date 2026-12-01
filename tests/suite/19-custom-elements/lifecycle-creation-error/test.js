import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.creation-error'],
	description: 'An exception thrown while the instance is created is reported as an uncaught error (an unhandled rejection); the host has no instance, and the next connection creates one (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },
	runtimeError: 'get_abort_signal_outside_reaction',

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-creation-error');
		el.setAttribute('fail', 'yes');
		document.body.append(el);
		await Promise.resolve();
		await new Promise((r) => setTimeout(r, 0));
		flushSync();
		assert.equal(el.shadowRoot.innerHTML, '');
		el.fail = 'no';
		el.remove();
		await Promise.resolve();
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>ok</p>');
		el.remove();
	}
});
