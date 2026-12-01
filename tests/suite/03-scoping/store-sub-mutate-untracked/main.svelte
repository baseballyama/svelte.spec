<script>
	import { writable } from 'svelte/store';
	const s = writable({ id: 0 });
	let counter = $state(3);
	$effect(() => {
		$s.id = counter;
		console.log('effect run');
	});
</script>

<button onclick={() => s.set({ id: 100 })}>ext</button>
<p>{$s.id}</p>
