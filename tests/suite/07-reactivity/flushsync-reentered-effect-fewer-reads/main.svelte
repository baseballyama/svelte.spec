<script>
	import { flushSync } from 'svelte';

	let step = $state(0);
	let a = $state(0);
	let b = $state(0);

	$effect(() => {
		const current = step;
		if (current !== 2) console.log(current, a + b);
		if (current === 1) {
			step = 2;
			flushSync();
		}
	});
</script>

<button onclick={() => (step = 1)}>1</button>
<button onclick={() => (step = 3)}>3</button>
<button onclick={() => (a = 5)}>a</button>
