import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements","css.scope.only-own-elements"],
	description: "Elements in if, each, key, svelte:element, svelte:boundary, snippets and component children bear the scope, also when they are created after updates; elements of the child component do not",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const check = () => {
			for (const el of target.querySelectorAll('.t')) {
				const own = !(el.localName === 'div' && el.parentElement === target && el.querySelector('em'));
				assert.equal(cs(el).color === 'rgb(255, 0, 0)', own, el.outerHTML);
			}
		};
		check();
		const [show, add, key, tag] = target.querySelectorAll('button');
		show.click();
		add.click();
		key.click();
		tag.click();
		flushSync();
		assert.ok(target.querySelector('u'));
		assert.ok(target.querySelector('section'));
		assert.equal(target.querySelectorAll('b').length, 2);
		check();
		show.click();
		tag.click();
		flushSync();
		assert.ok(target.querySelector('i'));
		check();
	}
});
