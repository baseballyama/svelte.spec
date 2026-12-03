<script>
	import { getContext } from 'svelte';
	import C15 from './C15.svelte';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	console.log('init 1 0');
	console.log('got 1 1 ' + String(getContext('a')));
</script>

<i id="m1"></i>
<C15>{#snippet sn7_0()}<C19 />{/snippet}{#snippet sn7_1()}<C20 />{/snippet}{#snippet sn7_2()}<C21 />{/snippet}</C15>
<C22 />
