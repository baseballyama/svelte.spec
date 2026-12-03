<script>
	import { render } from 'svelte/server';
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';

	export const api = { hydrate, unmount, flushSync, Child };

	// The harness renders this component on the server before it hydrates it, so the server-side
	// instance runs first and records the server output of Child; the client-side instance skips this.
	if (globalThis.__ssr_int_failed_1_2 === undefined) {
		globalThis.__ssr_int_failed_1_2 = render(Child, {
			props: {
				check: () => {
					throw new Error('bad');
				}
			},
			transformError: () => ({ "label": "\u003c!-- z -->", "n": 94, "list": ["\u003c!-- z -->", null, 6.5], "nested": { "ok": false, "more": "-->" } })
		}).body;
	}
</script>

<p>main</p>
