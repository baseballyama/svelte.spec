<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 2.1.0.1.0 0 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 2.1.0.1.0 1');
	});
	console.log('keys 2.1.0.1.0 2 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 2.1.0.1.0 3');
	});
</script>

<i id="m2.1.0.1.0"></i>
