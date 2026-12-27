<svelte:options runes={false} immutable />
<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<p>{p}</p>
