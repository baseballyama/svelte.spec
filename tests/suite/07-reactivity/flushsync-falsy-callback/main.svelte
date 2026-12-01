<script>
	import { flushSync } from 'svelte';
	let a = $state(0);
	function go() {
		a++;
		const results = [null, 0, '', false].map((v) => flushSync(v));
		console.log(results.map((r) => String(r)).join(',') + ' ' + document.querySelector('p').textContent);
	}
</script>

<button onclick={go}>go</button>
<p>{a}</p>
