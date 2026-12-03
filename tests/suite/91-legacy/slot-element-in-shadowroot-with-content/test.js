import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.shadowroot', 'legacy.slot.named'],
	description: 'A slot element inside a declarative shadow root template stays a regular, empty slot element even when the parent passes content for its name, on the client, on the server and after hydration; the slot element of the same name outside the template renders the content',
	kind: 'runtime',
	html: '<div><template shadowrootmode="open"><slot name="x"></slot></template></div><span><b slot="x">a</b></span><button>b</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<div><template shadowrootmode="open"><slot name="x"></slot></template></div><span><b slot="x">b</b></span><button>b</button>'
		);
	}
});
