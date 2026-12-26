import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.during-init'],
	description:
		'onMount called by a function that a template expression calls registers its callback in a runes component (no server mode: onMount does nothing there)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	html: '<p>0</p>',

	async test({ assert, logs }) {
		assert.deepEqual(logs, ['mount']);
	}
});
