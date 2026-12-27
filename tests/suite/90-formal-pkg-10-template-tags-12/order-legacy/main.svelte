<script>
	const initial = (value) => value;
	let n = initial(1);
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

<button onclick={() => { n = n + 1; }}>n</button>{#if n}{let x = log('x', 2)}{@const A = log('A', B + x)}{let y = log('y', A * 10)}{@const B = log('B', x * n)}{const z = log('z', B + y)}<p>{x}|{A}|{y}|{B}|{z}</p>{/if}
