<script>
	let s = $state(1);
</script>

<button onclick={() => (s = -s)}>flip</button>
<p>{#key 0 * s}<span>{Object.is(0 * s, -0) ? '-0' : '+0'}</span>{/key}</p>
