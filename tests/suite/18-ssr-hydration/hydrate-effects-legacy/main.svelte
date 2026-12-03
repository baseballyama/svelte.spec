<script>
	import { onMount, afterUpdate, hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let p;
	let n = 1;
	$: console.log('reactive ' + n);
	onMount(() => console.log('mount ' + p.isConnected));
	afterUpdate(() => console.log('afterUpdate'));
	function action(node) {
		console.log('action ' + (node === globalThis.__ssr18_adopted));
	}
	console.log('script');
	export const api = { getP: () => p, hydrate, mount, unmount, flushSync, Self };
</script>

<p bind:this={p} use:action>{n}</p>
