import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.methods-installed', 'lib.reactivity.date.methods-installed'],
	description: 'After an instance has been constructed, SvelteSet.prototype and SvelteDate.prototype have own overriding methods (client variant; whether they exist before the first construction is implementation-defined, so the test constructs first)',
	kind: 'runtime',
	modes: ['client'],

	test({ module: m, assert }) {
		new m.SvelteSet();
		new m.SvelteDate();
		for (const name of ['forEach', 'isDisjointFrom', 'isSubsetOf', 'isSupersetOf', 'difference', 'intersection', 'symmetricDifference', 'union']) {
			assert.ok(Object.hasOwn(m.SvelteSet.prototype, name), name);
			assert.notEqual(m.SvelteSet.prototype[name], Set.prototype[name], name);
		}
		const names = Object.getOwnPropertyNames(Date.prototype).filter(
			(n) => n.startsWith('get') || n.startsWith('to') || n.startsWith('set') || n === 'valueOf'
		);
		assert.ok(names.includes('getHours') && names.includes('setHours'));
		for (const name of names) {
			assert.ok(Object.hasOwn(m.SvelteDate.prototype, name), name);
			assert.notEqual(m.SvelteDate.prototype[name], Date.prototype[name], name);
		}
	}
});
