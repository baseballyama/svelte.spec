import { defineTest } from '#harness';

const sort = (list) => list.map((l) => l.join(' ')).sort();

export default defineTest({
	spec: ['use.destroy', 'attach.cleanup'],
	description: 'Destroying the component that renders the host element, by removing a child component or by calling unmount() on a root component, calls the destroy of the action and the cleanup of the attachment once (the relative order of the two is not asserted here; see use.order.destroy)',
	kind: 'runtime',
	html: '<button>hide</button><button>mount</button><button>unmount</button><p>child</p><div></div>',
	test({ target, assert, logs, flushSync }) {
		const [hide, mountButton, unmountButton] = target.querySelectorAll('button');
		logs.length = 0;
		hide.click();
		flushSync();
		assert.deepEqual(sort(logs), ['cleanup child', 'destroy child']);
		logs.length = 0;
		mountButton.click();
		flushSync();
		assert.htmlEqual(target.querySelector('div').innerHTML, '<p>root</p>');
		assert.deepEqual(sort(logs), ['action root true', 'attach root']);
		logs.length = 0;
		unmountButton.click();
		flushSync();
		assert.deepEqual(sort(logs), ['cleanup root', 'destroy root']);
		assert.htmlEqual(target.querySelector('div').innerHTML, '');
	}
});
