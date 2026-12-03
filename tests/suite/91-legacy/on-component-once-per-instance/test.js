import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.component-once'],
	description: 'The once state of a component listener belongs to each listener: every instance created by the same directive in an each block, and two instances of the same component, each receive the event once',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><button>c</button><button>d</button>',
	test({ target, assert, logs }) {
		const buttons = [...target.querySelectorAll('button')];
		for (const b of buttons) b.click();
		for (const b of buttons) b.click();
		assert.deepEqual(logs, [
			['each', 'a'],
			['each', 'b'],
			['static', 'c'],
			['static', 'd']
		]);
	}
});
