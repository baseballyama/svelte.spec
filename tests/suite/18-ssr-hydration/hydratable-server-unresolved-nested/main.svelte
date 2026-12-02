<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	// on the client, the first instance is hydrated by the harness over the server output: keep a copy of it
	const html = globalThis.document?.querySelector('main')?.innerHTML;
	if (html && globalThis.__ssr18_body === undefined) globalThis.__ssr18_body = html;
	const client = () => globalThis.__ssr18_side === 'client';
	const later = (v) => new Promise((res, rej) => (client() ? rej(new Error('should not run')) : setTimeout(() => res(v), 0)));
	const data = hydratable('partially_used', () => {
		console.log('fn');
		return { used: later('used value'), unused: later('unused value') };
	});
	export const api = { hydrate, unmount, flushSync, tick, Self };
</script>

<div>{await data.used}</div>
<svelte:boundary>
	<div>{await data.unused}</div>
	{#snippet pending()}
		<div>Loading...</div>
	{/snippet}
</svelte:boundary>
