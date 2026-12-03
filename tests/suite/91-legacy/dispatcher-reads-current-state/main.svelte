<script>
	import Child from './Child.svelte';
	let value = 1;
</script>

<Child {value} on:value={(e) => console.log(e.detail.value)} />
<button class="inc" on:click={() => value++}>inc</button>
