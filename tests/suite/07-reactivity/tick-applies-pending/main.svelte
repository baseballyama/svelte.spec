<script>
	import { tick } from 'svelte';
	let count = $state(0);
	$effect(() => {
		console.log('effect ' + count);
	});
	async function go() {
		count++;
		const result = await tick();
		console.log('after tick ' + document.querySelector('p').textContent + ' ' + result);
		const idle = tick();
		console.log('promise ' + (idle instanceof Promise));
		await idle;
		console.log('idle resolved');
	}
</script>

<button onclick={go}>go</button>
<p>{count}</p>
