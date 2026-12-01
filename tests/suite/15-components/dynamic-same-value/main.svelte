<script>
	import A from './A.svelte';

	let holder = $state.raw({ C: A });
</script>

<button onclick={() => (holder = { C: A })}>replace</button>
<holder.C />
