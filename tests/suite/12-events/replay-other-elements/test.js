import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.dispatch', 'event.replay.server', 'event.replay.attributes-removed'],
	description: 'load events received before hydration by server-rendered load/error elements other than img (link, embed, object, track; iframe is left out because the DOM used by the harness cannot create an iframe window) are dispatched again after hydration, and the hydrated elements have the attributes that client rendering gives them. The browser is emulated generically (see replay-dispatch). Only load events are used because the harness reports every error event that reaches the window as an uncaught error; the error case is covered by replay-error. Hydrate only: the replay concerns server-rendered HTML.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['hydrate'],
	async test({ target, assert, logs }) {
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, [
			['link', 'load'],
			['embed', 'load'],
			['object', 'load'],
			['track', 'load']
		]);
		assert.htmlEqual(
			target.innerHTML,
			'<link rel="x"><embed><object title=""></object><video><track></video>'
		);
	}
});
