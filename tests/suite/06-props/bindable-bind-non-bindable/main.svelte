<script>
	import Child from './Child.svelte';

	let value = $state('a');
</script>

<Child bind:value />
<p>{value}</p>
<button onclick={() => (value = 'b')}>parent</button>
