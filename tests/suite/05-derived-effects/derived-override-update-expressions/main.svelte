<script>
	let count = $derived(0);
	let a = count++;
	let b = count--;
	let c = ++count;
	let d = --count;
	let big = $derived(1n);
	let e = big++;
</script>

<output>{a} {b} {c} {d} {count} {e} {big}</output>
