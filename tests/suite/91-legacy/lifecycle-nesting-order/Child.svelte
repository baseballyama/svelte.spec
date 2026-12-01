<script>
	import { beforeUpdate, afterUpdate, onMount } from 'svelte';
	export let v;
	$: console.log('child $:', v);
	beforeUpdate(() => console.log('child before', v));
	afterUpdate(() => console.log('child after', v));
	onMount(() => console.log('child mount'));
</script>

<p>{v}</p>
