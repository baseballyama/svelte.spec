<script>
	import Child from './Child.svelte';
	let q = $state(2);
</script>

<Child {q} />
<u onclick={() => { q = 48; }}>u</u>
