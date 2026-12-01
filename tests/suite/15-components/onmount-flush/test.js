import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.effects-deferred'],
	description: 'mount creates the DOM synchronously but does not run effects or onMount callbacks; they run at the next flush (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><div></div>',

	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['after mount', 'mount', 'effect', 'after flushSync']);
		assert.htmlEqual(target.innerHTML, '<button>go</button><div><p>child</p></div>');
	}
});
