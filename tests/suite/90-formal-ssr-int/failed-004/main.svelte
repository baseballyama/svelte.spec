<script>
	import { render } from 'svelte/server';
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';

	export const api = { hydrate, unmount, flushSync, Child };

	// The harness renders this component on the server before it hydrates it, so the server-side
	// instance runs first and records the server output of Child; the client-side instance skips this.
	if (globalThis.__ssr_int_failed_1_4 === undefined) {
		globalThis.__ssr_int_failed_1_4 = render(Child, {
			props: {
				check: () => {
					throw new Error('bad');
				}
			},
			transformError: () => ({ "label": "\u003c/script>\u003cscript>1\u003c/script>", "n": 50, "list": ["a'b\"c&d\u003ce>", null, 4.5], "nested": { "ok": false, "more": "\u003c!--" } })
		}).body;
	}
</script>

<p>main</p>
