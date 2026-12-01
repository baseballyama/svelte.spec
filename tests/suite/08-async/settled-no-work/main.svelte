<script>
	import { settled } from 'svelte';

	let count = $state(0);

	async function update() {
		count += 1;
		await settled();
		console.log(document.querySelector('p').textContent);
	}

	async function idle() {
		await settled();
		console.log('idle');
	}
</script>

<button onclick={update}>update</button>
<button onclick={idle}>idle</button>

<p>{count}</p>
