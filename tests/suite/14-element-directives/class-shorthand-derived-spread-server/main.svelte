<script>
	let on = $state(false);
	const active = $derived(on);
	const props = { id: 'a' };
</script>

<p class="x" class:active {...props}>a</p>
