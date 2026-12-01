<script>
	let c = false;
</script>

<input type="checkbox" on:change={() => console.log('before', c)} bind:checked={c} on:change={() => console.log('after', c)} />
