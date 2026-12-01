import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.function', 'event.handler.arrow-lexical'],
	description: 'Dev mode: An arrow function handler keeps its lexical this (undefined at the top level of a component), not the element',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		target.querySelector('button').click();
		target.querySelector('p').dispatchEvent(new window.Event('ping'));
		window.dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, [['click', true], ['ping', true], ['window', true]]);
	}
});
