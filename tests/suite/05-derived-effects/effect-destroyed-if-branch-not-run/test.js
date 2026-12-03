import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.nested.destroy"],
	description: "An effect of an if branch that is removed by a user effect in the same flush in which a dependency of the branch effect was written does not run again. Effects only run on the client (ported from runtime-runes/effect-eager-if-removed-branch)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		assert.deepEqual(logs, ['item effect: go=false name=a']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['item effect: go=false name=a']);
		assert.htmlEqual(target.innerHTML, '<button>go</button>');
	}
});
