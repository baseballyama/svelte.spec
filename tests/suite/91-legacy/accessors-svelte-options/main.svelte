<svelte:options accessors />
<script>
	let v = 'a';
	export { v as value };
</script>

<p>{v}</p>
