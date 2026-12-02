<script>
	export let value = 'child default';
</script>

<button on:click={() => (value += '!')}>{value}</button>
