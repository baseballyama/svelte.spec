<script>
	import { getContext, onDestroy } from 'svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect(() => {
		console.log('run 0.1 0');
		return () => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null));
	});
	console.log('got 0.1 1 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.1 2 ' + (document.getElementById('m0.1') !== null)));
</script>

<i id="m0.1"></i>
<C6>{#snippet sn3_0()}<C7 />{/snippet}{#snippet sn3_1()}<C8 />{/snippet}</C6>
