<svelte:options runes={true} />

<script module>
	let v = 0;
	let s = $state({});
	export { v, s };
	console.log(s);
</script>

{v}
