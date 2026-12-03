import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field","derived.lazy.recompute"],
	description: "A component derived of a derived class field of an instance exported by another component's module script, and a derived of the state field, are updated after the state field is written in a microtask after mount. Not in hydrate mode: the module-level instance is shared between the modes of the test, so its state written by the client mode would be seen by the hydrate mode's server render (ported from runtime-runes/derived-unowned-2)",
	kind: 'runtime',
	modes: ["client","server"],
	html: "<div>d2: 3</div><div>d3: 3</div><div>d4: 3</div>",
	async test({ assert, target, logs, flushSync, raf }) {
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>d2: 3,4,5</div><div>d3: 3,4,5</div><div>d4: 3,4,5</div>');
	}
});
