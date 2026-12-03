<script>
	import { getAllContexts, getContext } from 'svelte';
	import C2 from './C2.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	console.log('keys 0.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0 1 ' + String(getContext('a')));
	console.log('init 0.0 2');
	$effect.pre(() => {
		console.log('init 0.0 3');
	});
	$effect(() => {
		console.log('run 0.0 4');
		return () => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
<C2 />
<C7>{#snippet sn3_0()}<C8 />{/snippet}{#snippet sn3_1()}<C9 />{/snippet}{#snippet sn3_2()}<C10 />{/snippet}</C7>
