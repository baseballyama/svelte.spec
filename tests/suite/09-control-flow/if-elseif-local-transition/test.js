import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.elseif.local-transitions'],
	description: 'A local transition in an else if branch plays when the selection changes because of an earlier test; one in an if nested in an else branch does not',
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
	}
});
