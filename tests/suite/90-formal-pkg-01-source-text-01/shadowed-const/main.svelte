<script>
	let x = 0, y;
	$: y = x;
</script>

{#if x}{@const $state = 1}{$state}{/if}
