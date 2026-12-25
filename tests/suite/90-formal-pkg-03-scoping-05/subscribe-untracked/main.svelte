<script>
	import { say, custom, logged, objects } from './stores.js';
	let x = $state(0);
	const a = custom(0, { init: 1, reads: () => x });
	const b = custom(1, { init: 2, reads: () => x });
	const d = $derived((say(() => 'derived'), $b));
	$effect(() => {
		say(() => $a);
	});
	$effect(() => {
		say(() => d);
	});
</script>

<button onclick={() => { x = 1 }}></button>
<button onclick={() => { a.set(3) }}></button>
<button onclick={() => { b.set(4) }}></button>
<button onclick={() => { x = 2 }}></button>


