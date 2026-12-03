<script>
	let count = $state(0);
	const o = $state({ n: 0 });
	const doubled = $derived(count * 2);

	export function bump() {
		count++;
		o.n++;
	}

	queueMicrotask(() => {
		count += 10;
		o.n += 10;
	});
</script>

<p>{count} {doubled} {o.n}</p>
