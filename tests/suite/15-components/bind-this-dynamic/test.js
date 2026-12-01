import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.bind.this.dynamic'],
	description: 'bind:this on a dynamic component binds the current instance after a switch',
	kind: 'runtime',
	ssrHtml: '<button>swap</button><span></span>',
	html: '<button>swap</button><span>A</span>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><span>B</span>');
	}
});
