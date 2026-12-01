<script>
	import { run } from 'svelte/legacy';
	let a = $state(1);
	let b = $state(0);
	run(() => {
		console.log('run', a, document.querySelector('p')?.textContent ?? 'no dom');
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
<p>{a}</p>
