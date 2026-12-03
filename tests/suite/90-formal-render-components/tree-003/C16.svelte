<script>
	import { getAllContexts, onMount } from 'svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	onMount(() => {
		console.log('run 0.1 0');
	});
	console.log('keys 0.1 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1 2');
	});
</script>

<i id="m0.1"></i>
<C17>{#snippet sn6_0()}<C18 />{/snippet}{#snippet sn6_1()}<C19 />{/snippet}</C17>
