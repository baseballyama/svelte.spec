<script>
	let n = $state(0);
	const text = () => (n > 0 ? document.querySelector('p').textContent : '');
	$effect.pre(() => {
		console.log('pre', n, text());
	});
	$effect(() => {
		console.log('effect', n, document.querySelector('p').textContent);
		return () => console.log('teardown', n);
	});
</script>

<p>{n}</p>
<button onclick={() => n++}>inc</button>
