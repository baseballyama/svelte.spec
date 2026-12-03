import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.memo', 'reactivity.get.dynamic', 'batch.flushsync.nested'],
	description: 'A flush in which a user effect calls flushSync() while a pre effect invalidates itself does not change how later flushes treat deriveds: after the derived stops reading a source, writes to that source do not re-evaluate it (expected failure: the nested flush of the reference leaves a batch that it never processes behind, and from then on the reference re-evaluates the derived)',
	kind: 'runtime',
	isolate: true,
	modes: ['client', 'hydrate'],
	html: '<p>3</p><button>use b</button><button>a</button><button>b</button>',
	test({ target, assert, flushSync, logs }) {
		const [useB, a, b] = target.querySelectorAll('button');
		assert.deepEqual(logs.splice(0), ['evaluate', 'effect 0']);
		useB.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['evaluate']);
		a.click();
		flushSync();
		assert.deepEqual(logs.splice(0), []);
		b.click();
		flushSync();
		assert.deepEqual(logs, ['evaluate', 'effect 1']);
	}
});
