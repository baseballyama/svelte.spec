<script>
	import Child from './Child.svelte';

	let value = $state('a');
</script>

<button onclick={() => (value = value)}>same</button>
<button onclick={() => (value += '!')}>change</button>
<Child {value} />
<p>{value}</p>
