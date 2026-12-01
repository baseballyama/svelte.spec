<svelte:options immutable />
<script>
	import { afterUpdate } from 'svelte';
	export let obj;
	afterUpdate(() => console.log('imm after', obj.n));
</script>
