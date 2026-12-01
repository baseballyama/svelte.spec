import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.unmount.not-mounted'],
	description: 'Unmounting an object that is not the exports of a mounted component does nothing, except emitting lifecycle_double_unmount in development mode (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['lifecycle_double_unmount'],
	html: '<button>go</button>',

	test({ target }) {
		target.querySelector('button').click();
	}
});
