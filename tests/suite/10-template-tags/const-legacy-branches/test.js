import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.value', 'const.reactive', 'const.placement'],
	description: 'In legacy mode const tags in every branch of an if block and in the body and else branch of an each block have the values of their initializers, also when the branch changes or the variables they read change (ported from runtime-legacy/const-tag-if, const-tag-if-else, const-tag-if-else-if, const-tag-each, const-tag-each-else and const-tag-dependencies)',
	kind: 'runtime',
	html: '<button>pop</button><p>two 3x4 4</p><i>15</i><i>38</i>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>pop</button><p>one 3x4 11</p><i>22</i>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>pop</button><p>none 0</p><b>20</b>');
	}
});
