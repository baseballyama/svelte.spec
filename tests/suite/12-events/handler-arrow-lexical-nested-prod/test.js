import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.arrow-lexical', 'event.handler.this-and-arguments'],
	description:
		'An arrow function nested in a handler expression keeps its lexical this (undefined at the top level of a component); a function expression at the same place gets the element (production mode)',
	kind: 'runtime',
	compileOptions: { runes: true, dev: false },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		target.querySelector('button').click();
		for (const el of [target.querySelector('p'), target.querySelector('i'), target.querySelector('b'), window]) {
			el.dispatchEvent(new window.Event('ping'));
		}
		assert.deepEqual(logs, [
			['click', true],
			['ping', true],
			['call', true],
			['function', 'B'],
			['window', true]
		]);
	}
});
