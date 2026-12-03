import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.render', 'legacy.svelte-component.switch'],
	description: 'bind:this on svelte:component receives the exports of the current instance, also after the component changes (ported from runtime-legacy/dynamic-component-ref; on the server bind:this is never set, so the paragraph is empty)',
	kind: 'runtime',
	html: 'Foo <p>foo</p><button>switch</button>',
	ssrHtml: 'Foo <p></p><button>switch</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, 'Bar <p>bar</p><button>switch</button>');
	}
});
