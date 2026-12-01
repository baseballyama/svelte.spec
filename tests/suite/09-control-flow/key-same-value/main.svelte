<script>
	let n = $state(1);
	let k = $state(NaN);
</script>

<button onclick={() => (n += 2)}>add two</button>
<button onclick={() => (k = NaN)}>nan</button>
<p>{#key n % 2}<span>{n}</span>{/key}</p>
<p>{#key k}<span>{k}</span>{/key}</p>
