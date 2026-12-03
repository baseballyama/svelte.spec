<script>
	import { render } from 'svelte/server';
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';

	export const api = { hydrate, unmount, flushSync, Child };

	// The harness renders this component on the server before it hydrates it, so the server-side
	// instance runs first and records the server output of Child; the client-side instance skips this.
	if (globalThis.__ssr_int_failed_1_1 === undefined) {
		globalThis.__ssr_int_failed_1_1 = render(Child, {
			props: {
				check: () => {
					throw new Error('bad');
				}
			},
			transformError: () => ({ "label": "\u003c/p>\u003cb>y\u003c/b>", "n": 36, "list": ["--!>\u003ci>w\u003c/i>", null, 3.5], "nested": { "ok": true, "more": "-->" } })
		}).body;
	}
</script>

<p>main</p>
