import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.date.getter', 'lib.reactivity.date.getter-isolated'],
	description: 'A writing method whose argument overflows into another field re-runs the readers of every reading method whose result changed, and only those: setSeconds(60) changes the minutes but not the seconds, setMonth(13) changes the month and the year (ported from "date.setSeconds - edge cases" and "Date propagated changes" of src/reactivity/date.test.ts)',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const date = new m.SvelteDate(2023, 0, 2, 0, 0, 0, 0);
		const log = [];
		const stops = [
			m.watch(log, () => `s ${date.getSeconds()}`),
			m.watch(log, () => `m ${date.getMinutes()}`),
			m.watch(log, () => `mo ${date.getMonth()}`),
			m.watch(log, () => `y ${date.getFullYear()}`),
			m.watch(log, () => `d ${date.getDate()}`)
		];
		flushSync();
		assert.deepEqual(log.splice(0), ['s 0', 'm 0', 'mo 0', 'y 2023', 'd 2']);
		date.setSeconds(60);
		flushSync();
		assert.deepEqual(log.splice(0), ['m 1']);
		date.setSeconds(61);
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['m 2', 's 1']);
		date.setMonth(13);
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['mo 1', 'y 2024']);
		stops.forEach((s) => s());
	}
});
