<script>
	import { flushSync } from 'svelte';
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log('effect ' + a + ' ' + b);
	});
	function go() {
		a++;
		const result = flushSync(() => {
			console.log('fn ' + document.querySelector('p').textContent);
			b++;
			return 'result';
		});
		console.log('returned ' + result + ' ' + document.querySelector('p').textContent);
	}
</script>

<button onclick={go}>go</button>
<p>{a} {b}</p>
