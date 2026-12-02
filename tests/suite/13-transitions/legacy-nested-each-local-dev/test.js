import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/nested-transition-detach-each
export default defineTest({
	spec: ['transition.outro.local', 'transition.outro.immediate'],
	description: 'In development mode and legacy mode, local outros in nested each blocks do not play when an enclosing if block removes them; the content is removed at once',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div class="row"><div class="cell">1, a</div><div class="cell">1, b</div></div><div class="row"><div class="cell">2, a</div><div class="cell">2, b</div></div>');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
		assert.deepEqual(logs, []);
	}
});
