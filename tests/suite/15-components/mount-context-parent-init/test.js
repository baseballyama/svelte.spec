import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.context-parent'],
	description: 'A tree mounted during the initialization of a component sees the context of that component (client mode only: mount is unavailable during server rendering, which the server and hydrate modes would need to run this script)',
	kind: 'runtime',
	modes: ['client'],
	html: '<output>main</output>'
});
