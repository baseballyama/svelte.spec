<script>
	import { say, stores, objects } from './data.js';
	import Child from './Child.svelte';
	const [a, b] = stores;
	say(() => $a);
	say(() => $b);
	$effect(() => {
		say(() => $a);
	});
	$effect(() => {
		say(() => $b);
	});
</script>

<Child bind:p={$a} bind:q={$b.x} />
