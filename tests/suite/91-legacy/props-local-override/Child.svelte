<script>
	export let value;
</script>

<button on:click={() => (value += 10)}>{value}</button>
