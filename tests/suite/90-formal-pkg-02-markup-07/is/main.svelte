<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<p is="x-a"></p>
<svelte:element this={'p'} is={s}></svelte:element>
<C is="x-a" />
<p IS="x-a"></p>
