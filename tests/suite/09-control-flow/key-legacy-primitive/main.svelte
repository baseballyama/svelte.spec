<script>
	let n = 1;
	let other = 0;
	let s = 'a';
</script>

<button on:click={() => n++}>key</button>
<button on:click={() => other++}>other</button>
<button on:click={() => (s = 'a')}>same string</button>
<p>{#key n}<span>{n}:{other}</span>{/key}</p>
<p>{#key s}<b>{s}:{other}</b>{/key}</p>
