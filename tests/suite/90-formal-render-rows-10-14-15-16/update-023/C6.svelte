<script>
	import { onMount, setContext } from 'svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect.pre(() => {
		console.log('init 1 0');
	});
	onMount(() => {
		console.log('run 1 1');
		return () => console.log('teardown 1 1 ' + (document.getElementById('m1') !== null));
	});
	setContext('b', 8);
	console.log('init 1 3');
</script>

<i id="m1"></i>
<C7 />
<C8 />
