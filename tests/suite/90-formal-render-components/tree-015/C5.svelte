<script>
	import { getContext, onMount, setContext } from 'svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	console.log('got 2.1 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 2.1 1');
	});
	$effect.pre(() => {
		console.log('init 2.1 2');
	});
	onMount(() => {
		console.log('run 2.1 3');
		return () => console.log('teardown 2.1 3 ' + (document.getElementById('m2.1') !== null));
	});
	setContext('c', 8);
	onMount(() => {
		console.log('run 2.1 5');
		return () => console.log('teardown 2.1 5 ' + (document.getElementById('m2.1') !== null));
	});
</script>

<i id="m2.1"></i>
<C6 />
<C9 />
