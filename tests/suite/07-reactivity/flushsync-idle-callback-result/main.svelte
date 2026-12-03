<script>
	import { flushSync } from 'svelte';
	let count = $state(0);
	$effect(() => {
		console.log('effect ' + count);
	});
	function go() {
		const idle = flushSync();
		const result = flushSync(() => 'value');
		console.log('idle ' + String(idle) + ' result ' + result);
	}
</script>

<button onclick={go}>go</button>
