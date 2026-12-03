import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.alias-case', 'attr.runtime.boolean', 'attr.runtime.update'],
	description: 'Uppercase and mixed-case spellings of boolean attribute names with an expression value are applied as the boolean attribute, on the client and the server, initially and after updates',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>go</button> <input disabled="" required=""> <select multiple=""><option>a</option></select> <details open=""></details> <form novalidate=""></form>',
	test: ({ target, assert, flushSync }) => {
		target.querySelector('button')?.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button> <input> <select><option>a</option></select> <details></details> <form></form>');
		target.querySelector('button')?.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button> <input disabled="" required=""> <select multiple=""><option>a</option></select> <details open=""></details> <form novalidate=""></form>');
	}
});
