<svelte:options accessors />

<script>
	export let value = 1;
	export let other;
	$: console.log('value', value);
</script>

<p>{value} {other}</p>
