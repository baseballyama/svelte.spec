<script>
	import { setContext } from 'svelte';
	import C41 from './C41.svelte';
	import C42 from './C42.svelte';
	import C44 from './C44.svelte';
	import C45 from './C45.svelte';
	import C46 from './C46.svelte';
	setContext('c', 2);
	$effect(() => {
		console.log('run 1.1 1');
		return () => console.log('teardown 1.1 1 ' + (document.getElementById('m1.1') !== null));
	});
</script>

<i id="m1.1"></i>
<C41 />
<C42>{#snippet sn14_0()}<C44 />{/snippet}{#snippet sn14_1()}<C45 />{/snippet}{#snippet sn14_2()}<C46 />{/snippet}</C42>
