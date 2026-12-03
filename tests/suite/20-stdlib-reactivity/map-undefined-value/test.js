import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.get-present', 'lib.reactivity.map.get-absent'],
	description: 'A key whose value is undefined is a present key: has returns true, and its readers re-run when it is deleted and when it is set again (ported from "map handling of undefined values" and "map.has() and map.get() with undefined values" of src/reactivity/map.test.ts)',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['foo', undefined]]);
		const log = [];
		const stops = [m.watch(log, () => `has ${map.has('foo')}`), m.watch(log, () => `get ${map.get('foo')}`)];
		flushSync();
		assert.deepEqual(log.splice(0), ['has true', 'get undefined']);
		map.delete('foo');
		flushSync();
		assert.deepEqual(log.splice(0), ['has false', 'get undefined']);
		map.set('foo', undefined);
		flushSync();
		assert.deepEqual(log.splice(0), ['has true', 'get undefined']);
		map.set('foo', 1);
		flushSync();
		assert.deepEqual(log.splice(0), ['has true', 'get 1']);
		map.set('bar', undefined);
		assert.equal(map.has('bar'), true);
		assert.equal(map.get('bar'), undefined);
		stops.forEach((s) => s());
	}
});
