<script>
	import Child from './Child.svelte';
	let v;
	let o = 1;
</script>

<Child bind:value={v} other={o} extra="e" />
<button on:click={() => o++}>o</button>
<span>{v}</span>
