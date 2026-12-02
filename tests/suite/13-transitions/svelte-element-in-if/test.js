import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/dynamic-element-transition
export default defineTest({
	spec: ['transition.syntax', 'transition.intro.local', 'transition.outro.local'],
	description: 'A local transition on a svelte:element directly in an if branch plays its intro and outro when the branch is added and removed',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div style="opacity: 0;">DIV</div>');
		raf.tick(100);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div>DIV</div>');
		btn.click();
		flushSync();
		raf.tick(150);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div style="opacity: 0.5;">DIV</div>');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
