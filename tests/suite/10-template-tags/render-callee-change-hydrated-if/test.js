import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.callee-change', 'if.update.switch', 'api.hydrate.interactive'],
	description:
		'The content of an {#if} branch that starts with a render tag is removed completely when the branch is left, also after the render tag has changed to another snippet or to none (expected failure in hydrate mode: the reference leaves the content in the document)',
	kind: 'runtime',
	html: '<button>flag</button><button>show</button><section><i>a</i></section><section><i>a</i><u></u></section>',
	test({ target, assert, flushSync }) {
		const [flag, show] = target.querySelectorAll('button');
		const html = () => [...target.querySelectorAll('section')].map((s) => s.innerHTML);
		const equal = (expected) => html().forEach((h, i) => assert.htmlEqual(h, expected[i], `section ${i}`));

		flag.click();
		flushSync();
		equal(['<b>b</b>', '<u></u>']);

		show.click();
		flushSync();
		equal(['', '']);

		show.click();
		flushSync();
		equal(['<b>b</b>', '<u></u>']);
	}
});
