<svelte:options runes={false} />
<script>
	import { beforeUpdate } from 'svelte';
	export let p;
	export let reset;
	beforeUpdate(() => {
		if (p === 9) reset();
	});
</script>
