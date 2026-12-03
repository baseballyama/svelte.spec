import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.value', 'const.reactive'],
	description: 'In legacy mode a const tag in a nested each block shadows the one of the outer block only inside it, and names declared inside functions of an initializer (parameters, local constants and function declarations) shadow outer bindings only inside those functions (ported from runtime-legacy/const-tag-shadow, const-tag-shadow-2, const-tag-each-function, const-tag-each-arrow, const-tag-each-const, const-tag-each-duplicated-variable1/2/3 and const-tag-func-function)',
	kind: 'runtime',
	html: '<button>change</button><b>7</b><u>11</u><i>7</i><p>3 1/2/3 1/2/6</p><s>[12,13] 100</s>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><b>7</b><u>11</u><i>7</i><p>3 1/2/4 1/2/8</p><s>[12,13] 100</s>');
	}
});
