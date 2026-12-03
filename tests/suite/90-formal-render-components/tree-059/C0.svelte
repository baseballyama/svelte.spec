<script>
	import { getContext } from 'svelte';
	import C1 from './C1.svelte';
	import C12 from './C12.svelte';
	console.log('got r 0 ' + String(getContext('c')));
	$effect(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
	$effect.pre(() => {
		console.log('init r 2');
	});
</script>

<i id="mr"></i>
<C1 />
<C12 />
