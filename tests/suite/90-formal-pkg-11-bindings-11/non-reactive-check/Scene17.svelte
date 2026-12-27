<script>
	import Wrap from './Wrap.svelte';
	const o = { a: 'x', b: 'y' };
</script>

<Wrap><p bind:this={o.a}></p></Wrap>
