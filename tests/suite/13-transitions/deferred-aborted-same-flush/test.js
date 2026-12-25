import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.deferred', 'transition.fn.deferred-each-run', 'transition.outro.nested-global-resume'],
	description:
		'A deferred configuration is not called for a run that is aborted before the microtask: one flush selects content again and removes a nested block whose element has a global in: directive',
	kind: 'runtime',
	html: '<button>out</button><button>resume and close</button><p>a</p><i>b</i>',

	test({ target, assert, flushSync, raf, logs }) {
		const [out, resume] = target.querySelectorAll('button');
		logs.length = 0;
		out.click();
		flushSync();
		raf.tick(50);
		resume.click();
		flushSync();
		raf.tick(200);
		assert.equal(target.querySelector('i'), null);
		assert.equal(target.querySelector('p').textContent, 'a');
		assert.deepEqual(logs, ['function']);
	}
});
