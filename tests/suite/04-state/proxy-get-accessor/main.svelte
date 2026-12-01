<script>
	const text = $state({
		value: 'svelte',
		get upper() {
			return this.value.toUpperCase();
		},
		set upper(v) {
			this.value = v.toLowerCase();
		}
	});
</script>

<button onclick={() => (text.value = 'kit')}>value</button>
<button onclick={() => (text.upper = 'RUNES')}>upper</button>
<p>{text.upper} {text.value}</p>
