<script>
	import { hydratable, hydrate, unmount, flushSync, tick } from 'svelte';
	import { render } from 'svelte/server';
	import Self from './main.svelte';
	import Other from './Other.svelte';
	export const api = { hydrate, unmount, flushSync, tick, Self };

	// the function given to $effect.root is called on the client and never on the server (effect.server)
	let on_client = false;
	$effect.root(() => {
		on_client = true;
	})();
	const side = globalThis.__ssr18_side ?? 'server';

	const k = hydratable('k', () => new Promise((r) => setTimeout(() => r('main ' + side), 20)));
	// only the client asks for the key that only the other render has
	const other = on_client ? hydratable('other_only', () => 'fn ' + side) : 'not called';
	// on the server, another render runs concurrently with this one
	const nested = on_client ? null : render(Other);
	const nested_text = nested ? (await nested).body.replace(/<[^>]*>/g, '').trim() : '';
</script>

<p>{await k}</p>
<p>{other}</p>
<p>{nested_text}</p>
