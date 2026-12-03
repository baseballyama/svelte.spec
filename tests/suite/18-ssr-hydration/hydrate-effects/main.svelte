<script>
	import { onMount, hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let p;
	$effect(() => console.log('effect ' + p.isConnected));
	onMount(() => console.log('mount'));
	export const api = { getP: () => p, hydrate, unmount, flushSync, Self };
	function action(node) {
		console.log('action ' + (node === globalThis.__ssr18_adopted));
	}
	function attach(node) {
		console.log('attach ' + (node === globalThis.__ssr18_adopted));
	}
	console.log('script');
</script>

<p bind:this={p} use:action {@attach attach}>x</p>
