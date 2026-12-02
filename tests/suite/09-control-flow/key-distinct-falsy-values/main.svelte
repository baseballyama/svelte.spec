<script>
	const values = [undefined, null, 0, '', false, 0n, NaN, '0'];
	let i = $state(0);
	const key = $derived(values[i]);
</script>

<button onclick={() => i++}>next</button>
<p>{#key key}<span>{String(key)}</span>{/key}</p>
