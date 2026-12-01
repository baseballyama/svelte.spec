import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.update.switch'],
	description: 'When a different branch is selected, the previous content is removed and the new branch is created; returning to a branch creates fresh content',
	kind: 'runtime',
	html: '<button>toggle</button><button>other</button><output><span>a</span></output>',

	test({ target, assert, flushSync }) {
		const [toggle, other] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const a = output.querySelector('span');

		toggle.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>c</span>');
		assert.equal(a.isConnected, false);

		other.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>b</span>');

		toggle.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>a</span>');
		assert.notEqual(output.querySelector('span'), a);
	}
});
