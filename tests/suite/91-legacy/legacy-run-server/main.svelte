<script>
	import { run } from 'svelte/legacy';
	let x = 0;
	run(() => {
		x = 5;
	});
</script>

<p>{x}</p>
