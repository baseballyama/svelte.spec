import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.elseif.local-transitions'],
	description: 'A local transition in an else if branch plays (outro and intro) when the selection changes because of an earlier test; one in an if nested in an else branch plays neither when the outer block removes nor when it selects the else branch again',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		const [chain, nested] = target.querySelectorAll('output');
		raf.tick(200);

		button.click();
		flushSync();
		assert.htmlEqual(nested.innerHTML, '<i>x</i>');
		assert.ok(chain.querySelector('p'), 'the else if branch outros');
		raf.tick(250);
		assert.ok(chain.querySelector('p'));
		raf.tick(400);
		assert.htmlEqual(chain.innerHTML, '<i>x</i>');

		button.click();
		flushSync();
		const chained = chain.querySelector('p');
		const inner = nested.querySelector('p');
		assert.ok(chained);
		assert.ok(inner);
		raf.tick(450);
		assert.ok(chained.style.opacity !== '' && Number(chained.style.opacity) < 1, 'the intro of the else if branch plays');
		assert.equal(inner.style.opacity, '', 'the intro inside the nested if block does not play');
		raf.tick(600);
		assert.htmlEqual(chain.innerHTML, '<p>chain</p>');
		assert.htmlEqual(nested.innerHTML, '<p>nested</p>');
	}
});
