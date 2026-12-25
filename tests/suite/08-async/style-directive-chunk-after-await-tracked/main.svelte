<script>
	let margin = $state(4);
	const top = Promise.resolve('3px');
</script>

<button onclick={() => (margin += 1)}>inc</button>
<div style:margin="{await top} {margin}px">x</div>
