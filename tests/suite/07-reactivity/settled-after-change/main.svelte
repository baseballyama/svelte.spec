<script>
	import { settled } from 'svelte';
	let count = $state(0);
	async function go() {
		count++;
		await settled();
		console.log('settled ' + document.querySelector('p').textContent);
		await settled();
		console.log('settled idle');
	}
</script>

<button onclick={go}>go</button>
<p>{count}</p>
