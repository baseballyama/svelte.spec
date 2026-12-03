<script>
	import { getAllContexts, setContext } from 'svelte';
	setContext('c', 7);
	console.log('init 2.0.1.0.1 1');
	console.log('keys 2.0.1.0.1 2 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 2.0.1.0.1 3');
	});
</script>

<i id="m2.0.1.0.1"></i>
