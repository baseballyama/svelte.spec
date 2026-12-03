<script>
	import { getContext, setContext } from 'svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	console.log('got 1 0 ' + String(getContext('c')));
	console.log('got 1 1 ' + String(getContext('a')));
	setContext('a', 7);
	setContext('c', 1);
</script>

<i id="m1"></i>
<C3>{#snippet sn1_0()}<C5 />{/snippet}{#snippet sn1_1()}<C6 />{/snippet}{#snippet sn1_2()}<C7 />{/snippet}</C3>
<C8 />
