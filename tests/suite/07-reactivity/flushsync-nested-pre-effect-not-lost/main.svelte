<script>
	import { flushSync } from 'svelte';
	let n = $state(5);
	let open = $state(false);
	$effect.pre(() => {
		if (n < 3) n++;
	});
	$effect(() => {
		open;
		flushSync();
	});
</script>

<button
	onclick={() => {
		n = 0;
		open = !open;
	}}>zero</button
>
<p>{n}</p>
