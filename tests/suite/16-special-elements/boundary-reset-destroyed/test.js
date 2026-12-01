import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-destroyed'],
	description: 'Calling reset after the boundary was destroyed does nothing (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>failed</p><button>hide</button><button>reset</button>',
	runtimeWarnings: [],
	test({ target, flushSync, assert }) {
		const [hide, reset] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		reset.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>reset</button>');
	}
});
