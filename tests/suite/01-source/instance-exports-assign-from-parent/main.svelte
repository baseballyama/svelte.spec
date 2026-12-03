<script>
	import Sub from './Sub.svelte';
	let sub = $state();
</script>

<Sub bind:this={sub} />
<button onclick={() => sub.count++}>{sub?.count} / {sub?.doubled}</button>
