<script>
	import { onDestroy, onMount } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	$effect.pre(() => {
		console.log('init r 1');
	});
	onMount(() => {
		console.log('run r 2');
		return () => console.log('teardown r 2 ' + (document.getElementById('mr') !== null));
	});
	onDestroy(() => console.log('teardown r 3 ' + (document.getElementById('mr') !== null)));
</script>

<i id="mr"></i>
<C1>{#snippet sn0_0()}<C2 />{/snippet}{#snippet sn0_1()}<C4 />{/snippet}</C1>
<C6 />
