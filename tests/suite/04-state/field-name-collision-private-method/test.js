import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.reactive', 'state.field.private-receiver'],
	description:
		'A public state field coexists with a user private method of the same name (#tree): the class compiles without warnings, the field is reactive and the method is callable (port of runtime-runes/class-disabinguate-private-method-definition)',
	kind: 'runtime',
	warnings: [],
	html: '<button>call</button><button>set</button><p>a </p>',

	async test({ target, assert, flushSync, tick }) {
		const [call, set] = target.querySelectorAll('button');
		set.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>ab </p>');
		call.click();
		await tick();
		await tick();
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>ab method</p>');
	}
});
