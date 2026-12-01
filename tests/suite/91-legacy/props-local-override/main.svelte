<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<Child value={n} />
<button on:click={() => n++}>parent</button>
<p>{n}</p>
