import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.dispatch', 'event.replay.server', 'event.replay.attributes-removed'],
	description:
		'load events received before hydration by server-rendered style and script elements nested in the template (load/error elements, not the top-level style and script of the component) are dispatched again after hydration, and the hydrated elements have the attributes that client rendering gives them. The script has a non-JavaScript type so that its (empty) content is not run. The browser is emulated generically (see replay-dispatch). Hydrate only: the replay concerns server-rendered HTML.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['hydrate'],
	async test({ target, assert, logs }) {
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, [
			['style', 'load'],
			['script', 'load']
		]);
		assert.htmlEqual(target.innerHTML, '<div><style></style><script type="text/x-none"></script></div>');
	}
});
