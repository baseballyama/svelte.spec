<script>
	import { onDestroy } from 'svelte';
	import C1 from './C1.svelte';
	$effect.pre(() => {
		console.log('init r 0');
	});
	console.log('init r 1');
	console.log('init r 2');
	onDestroy(() => console.log('teardown r 3 ' + (document.getElementById('mr') !== null)));
</script>

<i id="mr"></i>
<C1 />
