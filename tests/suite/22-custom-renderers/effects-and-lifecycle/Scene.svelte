<svelte:options customRenderer="./renderer.js" />
<script>
	import { onMount, onDestroy } from 'svelte';
	let n = $state(0);
	export function inc() { n += 1; }
	$effect.pre(() => { console.log('pre', n); });
	$effect(() => { console.log('effect', n); return () => console.log('teardown', n); });
	onMount(() => console.log('mount'));
	onDestroy(() => console.log('destroy'));
</script>
<box>{n}</box>
