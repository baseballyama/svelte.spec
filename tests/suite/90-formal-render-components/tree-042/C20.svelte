<script>
	import { onDestroy } from 'svelte';
	import C21 from './C21.svelte';
	$effect(() => {
		console.log('run 1.0 0');
	});
	$effect.pre(() => {
		console.log('init 1.0 1');
	});
	onDestroy(() => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null)));
</script>

<i id="m1.0"></i>
<C21 />
