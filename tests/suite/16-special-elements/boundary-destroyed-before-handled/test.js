import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.destroyed-before-handled'],
	description: 'When a boundary is destroyed while the promise returned by transformError for its exception is pending, onerror is not called and the failed snippet is not rendered when the promise resolves (client only: the test mounts with transformError)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>main</p>',
	async test({ instance, document, logs, assert }) {
		const { mount, unmount, flushSync, tick, Child } = instance.api;
		const resolvers = [];
		const d = document.createElement('div');
		document.body.appendChild(d);
		const exports = mount(Child, {
			target: d,
			transformError: (error) => new Promise((resolve) => resolvers.push(() => resolve(error)))
		});
		try {
			flushSync();
			const [error, hide] = d.querySelectorAll('button');
			error.click();
			flushSync();
			await tick();
			assert.equal(resolvers.length, 1);
			hide.click();
			flushSync();
			resolvers[0]();
			await tick();
			await tick();
			assert.htmlEqual(d.innerHTML, '<button>error</button><button>hide</button>');
			assert.deepEqual(logs, []);
		} finally {
			await unmount(exports);
			d.remove();
		}
	}
});
