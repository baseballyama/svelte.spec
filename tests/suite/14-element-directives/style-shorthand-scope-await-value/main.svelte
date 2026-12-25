<script>
	export let color;
	const p = Promise.resolve('red');
</script>

{#await p then color}<p style:color>x</p>{/await}
