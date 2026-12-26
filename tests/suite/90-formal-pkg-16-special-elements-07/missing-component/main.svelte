<script>
	import { render } from 'svelte/server';
	import { hydrate, unmount, flushSync } from 'svelte';
	import Root from './Root.svelte';

	const values = $state({ a: '1', more: true, l: [1, 2] });
	const v = (name) => values[name];
	export const api = { hydrate, unmount, flushSync, values, v, Component: Root };

	// The harness renders this component on the server before it hydrates it, so the server-side instance runs
	// first and renders Root; the client-side instance skips this.
	globalThis.__pkg16_07 ??= {
		body: render(Root, { props: { v } }).body,
		head: render(Root, { props: { v: (name) => ({ a: '1', more: false, l: [1, 2] })[name] } }).head
	};
</script>

<p>main</p>
