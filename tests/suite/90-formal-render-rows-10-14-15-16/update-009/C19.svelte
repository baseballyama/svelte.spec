<script>
	import { onMount, setContext } from 'svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	onMount(() => {
		console.log('run 1.1.1 0');
	});
	setContext('b', 9);
	onMount(() => {
		console.log('run 1.1.1 2');
	});
	$effect.pre(() => {
		console.log('init 1.1.1 3');
	});
	console.log('init 1.1.1 4');
	$effect(() => {
		console.log('run 1.1.1 5');
		return () => console.log('teardown 1.1.1 5 ' + (document.getElementById('m1.1.1') !== null));
	});
</script>

<i id="m1.1.1"></i>
<C20 />
<C21 />
