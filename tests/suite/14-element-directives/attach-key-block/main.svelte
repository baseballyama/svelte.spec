<script>
	let k = $state(0);
	function att(node) {
		const id = k;
		console.log('attach', id);
		return () => console.log('cleanup', id);
	}
</script>

<button onclick={() => k++}>next</button>
{#key k}
	<div {@attach att}></div>
{/key}
