<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C8 from './C8.svelte';
	onMount(() => {
		console.log('run 0 0');
		return () => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null));
	});
	onDestroy(() => console.log('teardown 0 1 ' + (document.getElementById('m0') !== null)));
	console.log('got 0 2 ' + String(getContext('b')));
</script>

<i id="m0"></i>
<C2>{#snippet sn0_0()}<C3 />{/snippet}{#snippet sn0_1()}<C4 />{/snippet}{#snippet sn0_2()}<C5 />{/snippet}</C2>
<C8 />
