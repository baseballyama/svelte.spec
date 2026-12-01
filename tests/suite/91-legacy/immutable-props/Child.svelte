<svelte:options immutable />
<script>
	export let obj;
	$: console.log('child saw', obj.n);
</script>
