<script>
	import { untrack } from 'svelte';

	// an effect gives the component a component context (see the NOTE of sec-state-unsafe-mutation)
	$effect(() => {});

	let count = $state(0);
	let other = $state(0);
</script>

<p>{$state.eager(untrack(() => {
	other++;
	return count;
}))}</p>
