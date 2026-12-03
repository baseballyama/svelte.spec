import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field","derived.lazy.recompute"],
	description: "A derived field of an instance created in a microtask, outside any reaction, and read there before its state field is written in a later microtask, has the new value when the template reads it (ported from runtime-runes/derived-unowned-5)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	async test({ assert, target, logs, flushSync, raf }) {
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>Zeeba Neighba</div>');
	}
});
