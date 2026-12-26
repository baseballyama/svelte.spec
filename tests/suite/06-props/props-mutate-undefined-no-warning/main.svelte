<script>
	import Child from './Child.svelte';
	let u = $state();
</script>

<Child value={u} />
<button onclick={() => (u = { n: 5 })}>pass</button>
