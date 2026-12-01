<script>
	import { render } from 'svelte/server';
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';

	export const api = { hydrate, unmount, flushSync, Child };

	// The harness renders this component on the server before it hydrates it, so the server-side
	// instance runs first and records the server output of Child; the client-side instance skips this.
	if (globalThis.__spec16_failed_html === undefined) {
		globalThis.__spec16_failed_html = render(Child, {
			props: {
				check: () => {
					throw new Error('bad');
				}
			},
			transformError: (error) => ({ message: 'T ' + error.message, when: new Date(0), gone: undefined })
		}).body;
	}
</script>

<p>main</p>
