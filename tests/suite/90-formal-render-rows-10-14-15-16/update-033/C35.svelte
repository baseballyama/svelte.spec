<script>
	import { getAllContexts } from 'svelte';
	import C36 from './C36.svelte';
	import C38 from './C38.svelte';
	import C39 from './C39.svelte';
	console.log('keys 1.0 0 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0"></i>
<C36>{#snippet sn13_0()}<C38 />{/snippet}{#snippet sn13_1()}<C39 />{/snippet}</C36>
