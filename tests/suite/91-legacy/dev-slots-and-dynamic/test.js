import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.named', 'legacy.slot.props-reactive', 'legacy.let.default', 'legacy.svelte-component.switch'],
	description: 'In development mode, slots, let: directives and svelte:component behave as in production mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<div>T<b>2</b></div><button>inc</button><button>swap</button>',
	test({ target, assert, flushSync }) {
		const [inc, swap] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>T<b>4</b></div><button>inc</button><button>swap</button>');
		swap.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>other</p><button>inc</button><button>swap</button>');
	}
});
