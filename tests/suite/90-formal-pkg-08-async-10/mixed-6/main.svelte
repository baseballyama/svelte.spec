<script>
	import { render } from 'svelte/server';
	import { hydrate, unmount } from 'svelte';
	import Root from './Root.svelte';

	const values = { v1: false, v2: true, v3: false, v4: false, v5: true, v6: true, v7: 6, v8: 'x7', v9: true, v10: 1 };
	export const api = { hydrate, unmount, values, Root };

	// The harness renders this component on the server before it hydrates it, so the server-side instance runs
	// first and renders Root; the client-side instance skips this.
	globalThis.__pkg08_10 ??= render(Root, { props: { q: async (name) => values[name] } }).then((r) => r.body);
</script>

<p>main</p>
