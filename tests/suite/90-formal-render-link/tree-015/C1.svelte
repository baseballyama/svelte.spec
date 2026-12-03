<script>
	import { onMount } from 'svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	$effect.pre(() => {
		console.log('init 0.0 0');
	});
	onMount(() => {
		console.log('run 0.0 1');
		return () => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
<C2>{#snippet sn1_0()}<C3 />{/snippet}{#snippet sn1_1()}<C4 />{/snippet}{#snippet sn1_2()}<C5 />{/snippet}</C2>
