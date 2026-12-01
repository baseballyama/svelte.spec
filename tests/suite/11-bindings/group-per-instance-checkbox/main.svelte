<script>
	import Child from './Child.svelte';

	let picked = $state([]);
</script>

<Child bind:group={picked} value="a" />
<Child bind:group={picked} value="b" />
<output>{JSON.stringify(picked)}</output>
