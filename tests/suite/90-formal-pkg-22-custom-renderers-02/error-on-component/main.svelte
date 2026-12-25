<svelte:options customRenderer="./renderer.js" />
<script>
	import { fade } from 'svelte/transition';
	import { flip } from 'svelte/animate';
	import Child from './Child.svelte';
	let v = $state(''), w = $state(0), node = $state(), xs = $state([1]);
	function f() {}
</script>
{#if xs}<Child on:tap={f} />{/if}
