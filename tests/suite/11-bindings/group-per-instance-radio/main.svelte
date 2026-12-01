<script>
	import Child from './Child.svelte';

	let picked = $state('a');
</script>

<Child bind:group={picked} value="a" />
<Child bind:group={picked} value="b" />
<output>{picked}</output>
