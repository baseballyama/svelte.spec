<script>
	import { onMount } from 'svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	onMount(() => {
		console.log('run 1 0');
		return () => console.log('teardown 1 0 ' + (document.getElementById('m1') !== null));
	});
	$effect.pre(() => {
		console.log('init 1 1');
	});
	$effect.pre(() => {
		console.log('init 1 2');
	});
</script>

<i id="m1"></i>
<C5 />
<C6 />
