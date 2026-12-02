import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.fallback.proxy', 'bindable.assign.proxy', 'props.fallback.not-proxied', 'props.reassign.local', 'props.reassign.not-proxied'],
	description: 'Object and array fallbacks of bindable props are deeply reactive, as are objects assigned to them; the object fallback of a non-bindable prop is not, but reassigning that prop updates it (ported from runtime-runes/props-default-reactivity)',
	kind: 'runtime',
	html: '<button>mutate: 0</button><button>reassign: 0</button><button>mutate: 0</button><button>reassign: 0</button><button>push: </button>',

	test({ target, assert, flushSync }) {
		const [btn1, btn2, btn3, btn4, btn5] = target.querySelectorAll('button');
		const text = () => [...target.querySelectorAll('button')].map((b) => b.textContent.split(': ')[1] ?? '').join('|');
		btn1.click();
		flushSync();
		assert.equal(text(), '1|1|0|0|');
		btn2.click();
		flushSync();
		assert.equal(text(), '2|2|0|0|');
		btn1.click();
		flushSync();
		assert.equal(text(), '3|3|0|0|');
		btn3.click();
		flushSync();
		assert.equal(text(), '3|3|0|0|');
		btn4.click();
		flushSync();
		assert.equal(text(), '3|3|2|2|');
		btn5.click();
		btn5.click();
		flushSync();
		assert.equal(text(), '3|3|2|2|0,1');
	}
});
