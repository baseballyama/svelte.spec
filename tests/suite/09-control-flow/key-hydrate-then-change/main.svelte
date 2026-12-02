<script>
	let n = $state(1);
	let other = $state(0);
</script>

<button onclick={() => other++}>other</button>
<button onclick={() => n++}>key</button>
<p>{#key n}<span>{n}:{other}</span>{/key}</p>
