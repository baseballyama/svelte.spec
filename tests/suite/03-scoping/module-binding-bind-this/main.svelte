<script module>
	let foo;
</script>

<script>
	import { onMount } from 'svelte';
	let bar = $state();
	onMount(() => (bar = foo));
</script>

<div bind:this={foo}>{bar?.tagName}</div>
