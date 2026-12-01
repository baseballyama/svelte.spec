<script>
	import Child from './Child.svelte';
	let n = $state(0);
	let show = $state(true);
</script>

{#if show}<Child {n} />{/if}
<button onclick={() => n++}>n</button>
<button onclick={() => (show = false)}>hide</button>
