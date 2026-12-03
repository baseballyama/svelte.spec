import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.update', 'use.destroy', 'attach.cleanup'],
	description: 'An exception thrown by the update or destroy function of an action, or by the cleanup function of an attachment when the attachment re-runs, is an error of the effect that called it and is handled by the nearest error boundary',
	kind: 'runtime',
	html: '<button>inc</button><button>hide</button><div></div><div></div><div></div><span></span>',
	test({ target, assert, logs, flushSync }) {
		const [inc, hide] = target.querySelectorAll('button');
		const errors = () => logs.filter((l) => typeof l === 'string' && l.endsWith('Error'));
		inc.click();
		flushSync();
		// the two boundaries handle their errors in the same flush; their relative order is not asserted
		assert.deepEqual(errors().sort(), ['RangeError', 'SyntaxError']);
		assert.ok(logs.some((l) => Array.isArray(l) && l[0] === 'update' && l[1] === 1));
		assert.htmlEqual(
			target.innerHTML,
			'<button>inc</button><button>hide</button><p>update failed</p><p>cleanup failed</p><div></div><span></span>'
		);
		hide.click();
		flushSync();
		assert.deepEqual(errors().slice(2), ['EvalError']);
		assert.equal(logs.filter((l) => l === 'destroy').length, 1);
		assert.htmlEqual(
			target.innerHTML,
			'<button>inc</button><button>hide</button><p>update failed</p><p>cleanup failed</p><p>destroy failed</p>'
		);
	}
});
