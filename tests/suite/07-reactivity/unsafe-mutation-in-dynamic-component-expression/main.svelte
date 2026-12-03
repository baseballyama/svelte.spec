<script>
	import Child from './Child.svelte';
	let count = $state(0);
	const store = {
		get Component() {
			count = 1;
			return Child;
		}
	};
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

<store.Component />
