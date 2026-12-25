<svelte:options runes customElement={null} />

<script>
	import { getAllContexts } from 'svelte';
	import C0_0 from './C0_0.svelte';
	import C0_1 from './C0_1.svelte';

	$effect(() => { console.log('run 0#0'); return () => console.log('teardown 0#0'); });
	console.log('keys 0#1' + ' ' + [...getAllContexts().keys()].join());
	console.log('init 0#2');
	console.log('init 0#3');
</script>

<C0_0 /><C0_1 />
