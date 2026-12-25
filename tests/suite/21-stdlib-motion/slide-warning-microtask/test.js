import { defineTest } from '#harness';

/** Creates an inline element in the document. */
function inline() {
	const node = document.createElement('span');
	document.body.append(node);
	return node;
}

export default defineTest({
	spec: ['lib.transition.slide.warning', 'lib.transition.slide.warning-once'],
	description:
		'In development mode, a call of slide in a microtask that was queued before the call that warned does not warn again; one in a microtask queued after it does (client only: the functions read computed styles of DOM elements)',
	compileOptions: { dev: true },
	runtimeWarnings: ['transition_slide_display', 'transition_slide_display'],
	kind: 'runtime',
	modes: ['client'],
	// test() inspects the warnings itself
	level: 'diagnostic',
	async test({ module, warnings, assert }) {
		const counts = [];
		const call = () => {
			module.slide(inline());
			counts.push(warnings.length);
		};
		Promise.resolve().then(call);
		call();
		Promise.resolve().then(call);
		for (let i = 0; i < 5; i++) await Promise.resolve();
		assert.deepEqual(counts, [1, 1, 2]);
	}
});
