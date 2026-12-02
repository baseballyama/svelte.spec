<script>
	import { render } from 'svelte/server';
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';

	export const api = { hydrate, unmount, flushSync, Child };
	export const queries = ['--><img src=x onerror=alert(1)><!--', '--!><img src=y><!--', '<!-- x -->'];

	// The harness renders this component on the server before it hydrates it, so the server-side
	// instance runs first and records the server output of Child; the client-side instance skips this.
	if (globalThis.__spec16_escape_html === undefined) {
		globalThis.__spec16_escape_html = queries.map(
			(query) => render(Child, { props: { query }, transformError: (error) => ({ message: error.message }) }).body
		);
	}
</script>

<p>main</p>
