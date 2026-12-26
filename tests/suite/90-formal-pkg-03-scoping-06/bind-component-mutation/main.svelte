<script>
	import { say, stores, objects } from './data.js';
	import Child from './Child.svelte';
	const [a] = stores;
	let raw = $state.raw(objects[3]);
	say(() => $a);
	say(() => raw);
	$effect(() => {
		say(() => $a);
	});
	$effect(() => {
		say(() => raw);
	});
</script>

<Child bind:p={$a} bind:q={raw} bind:r={$a.o} />
