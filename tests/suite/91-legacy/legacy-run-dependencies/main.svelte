<script>
	import { run } from 'svelte/legacy';
	let a = $state(1);
	let b = $state(10);
	let p;
	run(() => {
		console.log('run', a, p?.textContent ?? null);
	});
</script>

<p bind:this={p}>{a}</p>
<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
