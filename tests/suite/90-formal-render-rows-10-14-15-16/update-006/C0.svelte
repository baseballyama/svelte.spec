<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	import C9 from './C9.svelte';
	onMount(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	onDestroy(() => console.log('teardown r 1 ' + (document.getElementById('mr') !== null)));
	console.log('had r 2 ' + hasContext('c'));
</script>

<i id="mr"></i>
<C1>{#snippet sn0_0()}<C2 />{/snippet}{#snippet sn0_1()}<C5 />{/snippet}{#snippet sn0_2()}<C9 />{/snippet}</C1>
