<script>
	import { fade } from 'svelte/transition';
	import { flip } from 'svelte/animate';
	import Child from './Child.svelte';
	export let v = '', w = 0, node = undefined, xs = [1];
	function f() {}
</script>
{#await v then x}<box in:fade={{ duration: 1 }}>{x}</box>{/await}
