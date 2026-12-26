<svelte:options immutable />
<script>
	export let p;
	$: console.log('child ' + p.n);
	export const mutate = () => (p.n += 1);
</script>
