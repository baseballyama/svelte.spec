<script>
	let count = $state(0);
	$effect(() => {
		console.log('effect ' + count);
	});
	async function go() {
		count++;
		console.log('sync ' + document.querySelector('p').textContent);
		queueMicrotask(() => console.log('later microtask ' + document.querySelector('p').textContent));
		await Promise.resolve();
		console.log('after await ' + document.querySelector('p').textContent);
	}
</script>

<button onclick={go}>go</button>
<p>{count}</p>
