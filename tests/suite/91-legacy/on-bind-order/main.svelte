<script>
	let v = 'a';
	let w = 'a';
</script>

<input on:input={() => console.log('before', v)} bind:value={v} />
<input bind:value={w} on:input={() => console.log('after', w)} />
