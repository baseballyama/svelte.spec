<script>
	import Grandchild from './Grandchild.svelte';

	let { value = $bindable(), missing, throws, ...rest } = $props();

	function change() {
		// svelte-ignore ownership_invalid_mutation
		value.a = 5;
		rest.rested.a = 6;
		throws(() => {
			missing.a = 7;
		});
	}
</script>

<button onclick={change}>{value.a}</button>
<Grandchild bind:value />
<!-- svelte-ignore ownership_invalid_binding -->
<Grandchild bind:value />
