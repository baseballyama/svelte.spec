<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

<button onclick={() => { n = n + 1; }}>n</button>{#if n}<p>{d}{e}</p>{let a = log('a', n), b = log('b', a + 1)}{@const C = log('C', b * n)}{const d = log('d', C + n)}{let e = log('e', a + b + d)}{@const F = log('F', e + n)}<p>{a}{b}{C}{d}{e}{F}</p>{/if}
