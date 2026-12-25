<svelte:options immutable />

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let obj;
	beforeUpdate(() => console.log('B'));
	afterUpdate(() => console.log('A'));
</script>

<span>child</span>
