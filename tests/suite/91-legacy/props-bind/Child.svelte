<script>
	export let value = 'child default';
</script>

<button on:click={() => (value = 'from child')}>{value}</button>
