import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.svelte-element.reselect', 'transition.svelte-element.toggle', 'transition.reverse.outro-to-intro', 'transition.reverse.intro-to-outro'],
	description: 'A svelte:element whose tag becomes null and then its previous tag name again, in separate flushes during the outro, keeps its element and reverses the outro (and a later removal reverses the intro); when the tag becomes another name during the outro, the old element finishes its outro while a new element plays its intro',
	kind: 'runtime',
	ssrHtml: '<button>null</button><button>div</button><button>p</button><section><div>CONTENT</div></section>',

	test({ target, assert, flushSync, raf }) {
		const [toNull, toDiv, toP] = target.querySelectorAll('button');
		const section = /** @type {HTMLElement} */ (target.querySelector('section'));
		const go = (/** @type {HTMLElement} */ b) => {
			b.click();
			flushSync();
		};
		raf.tick(100);
		const div = /** @type {HTMLElement} */ (section.firstElementChild);

		go(toNull);
		raf.tick(150);
		assert.equal(div.style.opacity, '0.5');

		// the same tag again: the element is kept and its outro is reversed from 0.5 (50 ms)
		go(toDiv);
		assert.equal(section.children.length, 1);
		assert.equal(section.firstElementChild, div);
		raf.tick(175);
		assert.equal(div.style.opacity, '0.75');

		// removed again during the intro: the outro starts from 0.75 (75 ms)
		go(toNull);
		raf.tick(200);
		assert.equal(div.style.opacity, '0.5');
		assert.equal(section.firstElementChild, div);
		raf.tick(260);
		assert.equal(section.children.length, 0);

		go(toDiv);
		raf.tick(400);
		const div2 = /** @type {HTMLElement} */ (section.firstElementChild);
		assert.notEqual(div2, div);

		// another tag during the outro: the div finishes its outro, a new p plays its intro
		go(toNull);
		raf.tick(450);
		go(toP);
		raf.tick(475);
		assert.deepEqual([...section.children].map((el) => el.tagName), ['DIV', 'P']);
		assert.equal(section.children[0], div2);
		assert.equal(div2.style.opacity, '0.25');
		assert.equal(/** @type {HTMLElement} */ (section.children[1]).style.opacity, '0.25');
		raf.tick(600);
		assert.htmlEqual(section.innerHTML, '<p>CONTENT</p>');

		// back to div from null while a div that was created before is no longer being removed: a new element
		go(toNull);
		raf.tick(625);
		go(toDiv);
		raf.tick(650);
		assert.deepEqual([...section.children].map((el) => el.tagName), ['P', 'DIV']);
		raf.tick(800);
		assert.htmlEqual(section.innerHTML, '<div>CONTENT</div>');
	}
});
