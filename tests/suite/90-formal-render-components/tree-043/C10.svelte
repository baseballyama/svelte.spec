<script>
	import { onMount, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.0.0 0');
	});
	onMount(() => {
		console.log('run 1.0.0.0 1');
	});
	setContext('a', 7);
</script>

<i id="m1.0.0.0"></i>
