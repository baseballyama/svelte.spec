<script>
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
<C2>{#snippet sn2_0()}<C6 />{/snippet}{#snippet sn2_1()}<C7 />{/snippet}</C2>
<C8 />
