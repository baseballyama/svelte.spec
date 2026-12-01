<script>
	let a = $state(1);
	let o = $state({ deep: { v: 1 } });
	let other = $state(0);
</script>

{@debug a, o}
<button onclick={() => a++}>a</button>
<button onclick={() => o.deep.v++}>deep</button>
<button onclick={() => other++}>other {other}</button>
