import { defineTest } from '#harness';

/**
 * @param {string} html
 * @param {string} level
 * @param {typeof import('node:assert/strict')} assert
 */
function check(html, level, assert) {
	const results = [...html.matchAll(/<p>(.*?)<\/p>/g)].map((m) => m[1]);
	assert.equal(results.length, 7);
	for (const result of results) {
		// every call throws; the code is read from the message, whose format only the reference level fixes
		if (level === 'reference') assert.equal(result, 'lifecycle_outside_component');
		else assert.notEqual(result, 'no error');
	}
}

export default defineTest({
	spec: ['context.outside', 'context.create.get', 'context.create.set', 'context.create.has'],
	description: 'getContext, setContext, hasContext, getAllContexts and the get, set and has functions of createContext throw lifecycle_outside_component when called by the module script, outside any component, on the client and during server rendering',
	kind: 'runtime',

	test({ target, assert, level }) {
		check(target.innerHTML, level, assert);
	},

	testServer({ html, assert, level }) {
		check(html, level, assert);
	}
});
