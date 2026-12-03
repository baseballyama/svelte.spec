<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	console.log('keys r 0 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 9);
	console.log('got r 2 ' + String(getContext('b')));
	console.log('had r 3 ' + hasContext('c'));
	setContext('c', 6);
</script>

<i id="mr"></i>
<C1 />
<C2 />
<C3>{#snippet sn1_0()}<C6 />{/snippet}{#snippet sn1_1()}<C10 />{/snippet}{#snippet sn1_2()}<C11 />{/snippet}</C3>
