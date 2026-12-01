<script>
	import Child from './Child.svelte';

	let value = $state('initial');
</script>

<Child bind:value />
<p>{value}</p>
<button onclick={() => (value = 'from parent')}>parent</button>
