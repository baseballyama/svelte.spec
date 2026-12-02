<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	let n = 0;
	const text = () => document.querySelector('p')?.textContent ?? null;
	beforeUpdate(() => console.log('before', n, text()));
	afterUpdate(() => console.log('after', n, text()));
</script>

<p>{n}</p>
<button on:click={() => n++}>inc</button>
