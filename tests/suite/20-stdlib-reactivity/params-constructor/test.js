import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.params.constructor","lib.reactivity.builtins.subclass"],
	description: "new SvelteURLSearchParams accepts the arguments of new URLSearchParams and is an instance of it",
	kind: "runtime",

	test({ module: m, assert }) {
		const a = new m.SvelteURLSearchParams('?a=1&b=2');
		assert.ok(a instanceof URLSearchParams);
		assert.equal(a.toString(), 'a=1&b=2');
		assert.equal(new m.SvelteURLSearchParams('a=1').get('a'), '1');
		assert.equal(new m.SvelteURLSearchParams([['x', 'y'], ['x', 'z']]).getAll('x').join(), 'y,z');
		assert.equal(new m.SvelteURLSearchParams({ k: 'v' }).toString(), 'k=v');
		assert.equal(new m.SvelteURLSearchParams().size, 0);
		assert.equal(URLSearchParams.prototype.get.call(a, 'b'), '2');
	}
});
