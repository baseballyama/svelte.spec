<script>
	let n = $state(1);
</script>

<ce-t-data-undefined-primitive {n} flag t={true} u={undefined} z={null} s="text"></ce-t-data-undefined-primitive>
<button onclick={() => (n = null)}>clear</button>
