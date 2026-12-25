<script>
	let x = 0, y;
	$: y = x;
</script>

{#await 1 then $state}{$state}{/await}
