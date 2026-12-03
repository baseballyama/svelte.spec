<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import Self from './main.svelte';
	const client = () => globalThis.__ssr18_side === 'client';
	// the function given to $effect.root is called on the client and never on the server (effect.server)
	let on_client = false;
	$effect.root(() => {
		on_client = true;
	})();
	// the instance hydrated by the harness (on the client, before the test sets __ssr18_side) runs this before
	// any node is claimed: keep a copy of the server output that the harness put in its target (a fresh <main>),
	// because the target no longer shows the pending snippet once that instance has hydrated
	if (on_client && !client()) globalThis.__ssr18_body = globalThis.document.querySelector('main').innerHTML;
	// the promise left unawaited settles clearly later than the one the content awaits
	const later = (v, ms) => new Promise((res, rej) => (client() ? rej(new Error('should not run')) : setTimeout(() => res(v), ms)));
	const data = hydratable('partially_used', () => {
		console.log('fn');
		return { used: later('used value', 0), unused: later('unused value', 50) };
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
