<script>
	import { setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.2.0.1 0');
	});
	setContext('c', 5);
</script>

<i id="m2.2.0.1"></i>
