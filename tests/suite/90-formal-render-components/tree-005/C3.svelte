<script>
	import { onDestroy } from 'svelte';
	import C4 from './C4.svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.1 0');
	});
	onDestroy(() => console.log('teardown 0.0.0.1 1 ' + (document.getElementById('m0.0.0.1') !== null)));
</script>

<i id="m0.0.0.1"></i>
<C4 />
