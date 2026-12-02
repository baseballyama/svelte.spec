<script>
	let show = $state(false);

	let der1 = $derived(show);
	let der2 = $derived(typeof der1 === 'string');
	let der3 = $derived(der2 ? '1' : '0');
	let der4 = $derived(der3 + (der1 ? '1' : '0'));
</script>

<button onclick={() => (show = true)}>{der4}</button>
