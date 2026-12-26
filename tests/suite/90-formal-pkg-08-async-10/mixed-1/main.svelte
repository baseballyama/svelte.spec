<script>
	import { render } from 'svelte/server';
	import { hydrate, unmount } from 'svelte';
	import Root from './Root.svelte';

	const values = { v1: 0, v2: 'x1', v3: 2, v4: 'x3', v5: 4, v6: 'x5', v7: 1, v8: true, v9: 8, v10: 'x9' };
	export const api = { hydrate, unmount, values, Root };

	// The harness renders this component on the server before it hydrates it, so the server-side instance runs
	// first and renders Root; the client-side instance skips this.
	globalThis.__pkg08_10 ??= render(Root, { props: { q: async (name) => values[name] } }).then((r) => r.body);
</script>

<p>main</p>
