<script>
	import { getAllContexts } from 'svelte';
	console.log('init 1.1.0 0');
	$effect.pre(() => {
		console.log('init 1.1.0 1');
	});
	console.log('keys 1.1.0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.1.0"></i>
