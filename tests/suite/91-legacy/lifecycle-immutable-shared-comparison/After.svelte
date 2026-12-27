<svelte:options runes={false} immutable />
<script>
	import { afterUpdate } from 'svelte';
	export let p;
	afterUpdate(() => console.log('only after'));
</script>

<p>{p}</p>
