<script>
	import Child from './Child.svelte';

	let { value } = $props();

	function increment() {
		// svelte-ignore ownership_invalid_mutation
		value.count += 1;
	}
</script>

<button onclick={increment}>{value.count}</button>
<!-- svelte-ignore ownership_invalid_binding -->
<Child bind:value />
