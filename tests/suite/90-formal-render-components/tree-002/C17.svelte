<script>
	import { setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.1.2.1 0');
	});
	setContext('c', 1);
</script>

<i id="m1.0.1.2.1"></i>
