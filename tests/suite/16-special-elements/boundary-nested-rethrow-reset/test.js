import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.nested', 'svelte-boundary.no-handler', 'svelte-boundary.onerror-throws', 'svelte-boundary.reset'],
	description: 'An exception passes a boundary without handlers and a boundary whose onerror rethrows it, and is handled by the outer boundary; its reset recreates the inner boundaries and their content',
	kind: 'runtime',
	html: '0 <button>+</button>',
	test({ target, flushSync, logs, assert }) {
		let button = target.querySelector('button');
		button.click();
		button.click();
		flushSync();
		assert.deepEqual(logs, ['error caught']);
		assert.htmlEqual(target.innerHTML, '<div>too high</div><button>Retry</button>');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '0 <button>+</button>');
		button = target.querySelector('button');
		button.click();
		button.click();
		flushSync();
		assert.deepEqual(logs, ['error caught', 'error caught']);
		assert.htmlEqual(target.innerHTML, '<div>too high</div><button>Retry</button>');
	}
});
