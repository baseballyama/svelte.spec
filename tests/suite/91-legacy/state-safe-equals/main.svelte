<script>
	let count = 0;
	let value = NaN;
	$: console.log('count', count);
	$: console.log('value', value);
</script>

<button on:click={() => (count = 0)}>same</button>
<button on:click={() => (value = NaN)}>nan</button>
<button on:click={() => (count = 1)}>other</button>
