<script>
	export let value = 'default';
	export let other = 1;
</script>

<button on:click={() => (value += '!')}>{value} {other}</button>
<p>{Object.keys($$restProps).join(',')}</p>
