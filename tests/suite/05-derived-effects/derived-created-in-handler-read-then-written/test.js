import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.read.current","derived.lazy.recompute"],
	description: "Deriveds created in an event handler, read there once, and whose dependency is then written in the same handler, have the new values when the template reads them through getters (ported from runtime-runes/derived-unowned-4)",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>update</button><div>2</div><div>2</div><div>2</div><div>2</div>');
	}
});
