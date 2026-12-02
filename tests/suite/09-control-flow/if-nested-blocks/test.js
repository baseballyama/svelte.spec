import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.update.switch', 'if.update.same-branch'],
	description: 'If blocks nested in each blocks inside an if block switch independently; removing the outer branch removes the nested content and selecting it again recreates it from the current state',
	kind: 'runtime',
	html: '<button>outer</button><button>inner</button><button>push</button><output><div><b>a</b><b>b</b></div></output>',

	test({ target, assert, flushSync }) {
		const [outer, inner, push] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const div = output.querySelector('div');

		inner.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<div><i>a</i><i>b</i></div>');
		assert.equal(output.querySelector('div'), div);

		outer.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>off</p>');

		push.click();
		inner.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>off</p>');

		outer.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<div><b>a</b><b>b</b><b>c</b></div>');
		assert.notEqual(output.querySelector('div'), div);
	}
});
