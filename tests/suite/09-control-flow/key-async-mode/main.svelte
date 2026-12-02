<script>
	let n = $state(1);
</script>

<button onclick={() => n++}>next</button>
<p>{#key n}<span>{n}</span>{/key}</p>
<p>{#key await Promise.resolve(Math.floor(n / 2))}<b>{n}</b>{/key}</p>
