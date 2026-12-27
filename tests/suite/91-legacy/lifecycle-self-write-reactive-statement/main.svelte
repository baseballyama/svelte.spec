<script>
	import { afterUpdate } from 'svelte';
	let n = 0;
	let count = 0;
	$: double = count * 2;
	afterUpdate(() => {
		console.log(`after ${n} ${count} ${double}`);
		if (count < 2) count += 1;
	});
</script>

<p>{n} {count} {double}</p>
<button on:click={() => (n += 1, count = 1)}>x</button>
