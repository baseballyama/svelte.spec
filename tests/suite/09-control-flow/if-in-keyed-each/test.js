import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.update.switch', 'each.keyed.order'],
	description: 'If blocks inside the items of a keyed each block move with their item when the list is reordered and switch branches per item',
	kind: 'runtime',
	html: '<button>reverse</button><button>toggle middle</button><output><p>1</p><b>(1)</b><p>2</p><i>-</i><p>3</p><b>(3)</b></output>',

	test({ target, assert, flushSync }) {
		const [reverse, toggle] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		reverse.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>3</p><b>(3)</b><p>2</p><i>-</i><p>1</p><b>(1)</b>');

		toggle.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>3</p><b>(3)</b><p>2</p><b>(2)</b><p>1</p><b>(1)</b>');

		reverse.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>1</p><b>(1)</b><p>2</p><b>(2)</b><p>3</p><b>(3)</b>');
	}
});
