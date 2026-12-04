<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('got 1.0.0.0 0 ' + String(getContext('c')));
	console.log('keys 1.0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.0.0 2 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 1.0.0.0 3');
	});
	onMount(() => {
		console.log('run 1.0.0.0 4');
		return () => console.log('teardown 1.0.0.0 4 ' + (document.getElementById('m1.0.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 1.0.0.0 5 ' + (document.getElementById('m1.0.0.0') !== null)));
</script>

<i id="m1.0.0.0"></i>
<C14 />
<C15 />
