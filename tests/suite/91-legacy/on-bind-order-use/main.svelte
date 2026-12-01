<script>
	let v = 'a';
	function action() {}
</script>

<input use:action on:input={() => console.log('before', v)} bind:value={v} on:input={() => console.log('after', v)} />
