<script>
	import Child from './Child.svelte';
	let q = $state(5);
</script>

<Child {q} />
<u onclick={() => { q = 33; }}>u</u>
