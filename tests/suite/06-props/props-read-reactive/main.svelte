<script>
	import Child from './Child.svelte';

	let count = $state(0);
</script>

<button onclick={() => count++}>inc</button>
<Child {count} />
