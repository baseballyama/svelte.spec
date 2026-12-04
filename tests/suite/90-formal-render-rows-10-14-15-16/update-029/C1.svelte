<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	onMount(() => {
		console.log('run 0 0');
		return () => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null));
	});
	console.log('keys 0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0 2 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0 3 ' + (document.getElementById('m0') !== null)));
	onDestroy(() => console.log('teardown 0 4 ' + (document.getElementById('m0') !== null)));
</script>

<i id="m0"></i>
<C2>{#snippet sn0_0()}<C3 />{/snippet}{#snippet sn0_1()}<C4 />{/snippet}</C2>
<C5 />
