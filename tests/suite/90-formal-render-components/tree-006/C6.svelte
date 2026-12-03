<script>
	import { setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.0.0 0');
	});
	setContext('b', 3);
</script>

<i id="m0.1.0.0"></i>
