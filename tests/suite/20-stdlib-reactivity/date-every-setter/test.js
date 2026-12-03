import { defineTest } from '#harness';

// [setter, getter, new value]
const cases = [
	['setDate', 'getDate', 15],
	['setUTCDate', 'getUTCDate', 15],
	['setFullYear', 'getFullYear', 2030],
	['setUTCFullYear', 'getUTCFullYear', 2030],
	['setHours', 'getHours', 7],
	['setUTCHours', 'getUTCHours', 7],
	['setMilliseconds', 'getMilliseconds', 7],
	['setUTCMilliseconds', 'getUTCMilliseconds', 7],
	['setMinutes', 'getMinutes', 7],
	['setUTCMinutes', 'getUTCMinutes', 7],
	['setMonth', 'getMonth', 7],
	['setUTCMonth', 'getUTCMonth', 7],
	['setSeconds', 'getSeconds', 7],
	['setUTCSeconds', 'getUTCSeconds', 7],
	['setTime', 'getTime', 86400000],
	['setYear', 'getYear', 99]
];

export default defineTest({
	spec: ['lib.reactivity.date.getter', 'lib.reactivity.date.setter-returns', 'lib.reactivity.date.setter-same', 'lib.reactivity.date.methods-installed'],
	description: 'Every writing method of Date.prototype (including setYear of ECMA-262 Annex B when the host has it) re-runs the readers of the matching reading method with the value of the built-in, returns what the built-in returns, and re-runs nothing when called again with the same value (ported from the setter tests of src/reactivity/date.test.ts)',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		for (const [setter, getter, value] of cases) {
			if (typeof Date.prototype[setter] !== 'function') continue;
			const initial = new Date(2023, 0, 2, 0, 0, 0, 0);
			const date = new m.SvelteDate(initial);
			const plain = new Date(initial);
			const log = [];
			const stop = m.watch(log, () => date[getter]());
			flushSync();
			assert.equal(date[setter](value), plain[setter](value), setter);
			flushSync();
			assert.equal(date[setter](value), plain[setter](value), setter);
			flushSync();
			assert.deepEqual(log, [initial[getter](), plain[getter]()], setter);
			assert.equal(date.getTime(), plain.getTime(), setter);
			stop();
		}
	}
});
