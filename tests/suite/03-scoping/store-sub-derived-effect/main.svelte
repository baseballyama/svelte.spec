<script>
	import { writable } from 'svelte/store';
	const s = writable(1);
	let doubled = $derived($s * 2);
	$effect(() => {
		console.log('effect', $s);
	});
</script>

<button onclick={() => s.set(5)}>set</button>
<output>{doubled}</output>
