<svelte:options runes={false} immutable />
<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p = undefined;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<p>{p === undefined ? 'none' : p}</p>
