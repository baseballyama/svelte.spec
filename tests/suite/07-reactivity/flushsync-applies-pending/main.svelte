<script>
	import { flushSync } from 'svelte';
	let count = $state(0);
	$effect(() => {
		console.log('effect ' + count);
	});
	function go() {
		count++;
		const result = flushSync();
		console.log('flushed ' + document.querySelector('p').textContent + ' ' + result);
		console.log('again ' + flushSync());
	}
</script>

<button onclick={go}>go</button>
<p>{count}</p>
