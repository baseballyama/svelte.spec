import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.value', 'const.reactive', 'const.placement'],
	description: 'In legacy mode const tags in svelte:fragment and elements with a slot attribute read let: directive values and are updated when the slot props or the variables they read change (ported from runtime-legacy/const-tag-component, const-tag-component-without-let, let-directive-and-const-tag and let-directive-and-const-tag-slotted)',
	kind: 'runtime',
	html: '<button>change</button><div><p>120</p></div><div><p slot="box2">30+4</p></div><div><p>17</p></div>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><div><p>30</p></div><div><p slot="box2">5+6</p></div><div><p>12</p></div>');
	}
});
