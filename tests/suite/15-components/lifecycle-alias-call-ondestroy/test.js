import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.during-init', 'lifecycle.onmount.order', 'lifecycle.onmount.cleanup', 'lifecycle.ondestroy'],
	description: 'onMount and onDestroy reached through a local alias of an imported function apply to the instance being initialized: the child mounts before its parent, and its cleanup and onDestroy run when it is destroyed (runes mode, production build; proposed expected failure, see the NOTE in sec-currentcomponentcontext)',
	kind: 'runtime',
	compileOptions: { dev: false, runes: true },
	html: '<button>hide</button><p>child</p>',

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['mount child', 'parent mount']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>hide</button>');
		assert.deepEqual(logs, ['mount child', 'parent mount', 'cleanup child', 'destroy child']);
	}
});
