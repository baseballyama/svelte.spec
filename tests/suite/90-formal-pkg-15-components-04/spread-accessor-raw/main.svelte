<script>
	import Child from './Child.svelte';
	let o = $state.raw({ get a() { console.log('get a'); return 1; }, get b() { console.log('get b'); return 2; }, c: 3 });
</script>

<Child x="1" {...o} b="2" />
