<svelte:options runes customElement={null} />

<script>
	import C1_0_0 from './C1_0_0.svelte';
	import C1_0_1 from './C1_0_1.svelte';

	$effect(() => { console.log('run 1.0#0'); return () => console.log('teardown 1.0#0'); });
	$effect(() => { console.log('run 1.0#1'); return () => console.log('teardown 1.0#1'); });
	console.log('init 1.0#2');
</script>

<C1_0_0 /><C1_0_1 />
