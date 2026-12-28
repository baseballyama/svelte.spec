import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.callee-change', 'key.change', 'api.hydrate.interactive'],
	description:
		'The content of a {#key} block that starts with a render tag is replaced when the key changes, also after the render tag has changed to another snippet (expected failure in hydrate mode: the reference keeps the old content next to the new)',
	kind: 'runtime',
	html: '<button>flag</button><button>key</button><section><i>a</i><u></u></section>',
	test({ target, assert, flushSync }) {
		const [flag, key] = target.querySelectorAll('button');
		const section = target.querySelector('section');

		flag.click();
		flushSync();
		assert.htmlEqual(section.innerHTML, '<b>b</b><u></u>');

		key.click();
		flushSync();
		assert.htmlEqual(section.innerHTML, '<b>b</b><u></u>');
	}
});
