<script>
	import { flushSync } from 'svelte';
	let a = $state(0);
	function go() {
		try {
			flushSync(() => {
				a++;
				throw new Error('fn failed');
			});
		} catch (e) {
			console.log('caught ' + e.message + ' ' + document.querySelector('p').textContent);
		}
	}
</script>

<button onclick={go}>go</button>
<p>{a}</p>
