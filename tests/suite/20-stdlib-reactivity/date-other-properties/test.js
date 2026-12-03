import { defineTest } from '#harness';

/** @param {any} m */
function run({ module: m, assert }) {
	const date = new m.SvelteDate(0);
	assert.equal(date.constructor, m.SvelteDate);
	assert.equal(m.SvelteDate.prototype.constructor, m.SvelteDate);
	assert.equal(m.SvelteDate.prototype[Symbol.toPrimitive], Date.prototype[Symbol.toPrimitive]);
	assert.equal(date[Symbol.toPrimitive], Date.prototype[Symbol.toPrimitive]);
}

export default defineTest({
	spec: ['lib.reactivity.date.other-properties'],
	description: 'SvelteDate.prototype.constructor is SvelteDate (so is the constructor of an instance) and @@toPrimitive is the method of Date.prototype, in both variants (which other own properties the prototype has is implementation-defined, Annex E)',
	kind: 'runtime',

	test: run,
	testServer: run
});
