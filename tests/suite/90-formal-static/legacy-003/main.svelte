<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<slot bind:value={n}></slot>
