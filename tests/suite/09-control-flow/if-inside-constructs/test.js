import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.update.switch'],
	description: 'If blocks inside a snippet rendered twice, component children, svelte:element, svelte:boundary and a key block select and switch branches',
	kind: 'runtime',
	html: '<button>toggle</button><button>tag</button><p><i>s1</i><i>s2</i></p><span><i>child</i></span><div><i>el</i></div><i>boundary</i><i>key</i>',

	test({ target, assert, flushSync }) {
		const [toggle, tag] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<button>toggle</button><button>tag</button><p><b>s1</b><b>s2</b></p><span><b>child</b></span><div><b>el</b></div><b>boundary</b><b>key</b>'
		);

		tag.click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<button>toggle</button><button>tag</button><p><b>s1</b><b>s2</b></p><span><b>child</b></span><section><b>el</b></section><b>boundary</b><b>key</b>'
		);

		toggle.click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<button>toggle</button><button>tag</button><p><i>s1</i><i>s2</i></p><span><i>child</i></span><section><i>el</i></section><i>boundary</i><i>key</i>'
		);
	}
});
