<script>
	import { getContext, onMount } from 'svelte';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	import C9 from './C9.svelte';
	$effect(() => {
		console.log('run r 0');
	});
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
	console.log('got r 2 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init r 3');
	});
	$effect(() => {
		console.log('run r 4');
		return () => console.log('teardown r 4 ' + (document.getElementById('mr') !== null));
	});
</script>

<i id="mr"></i>
<C1 />
<C4 />
<C9 />
