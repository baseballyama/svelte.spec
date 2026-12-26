<script>
	import Leaf from './Leaf.svelte';
	let { q } = $props();
	const x = await q('s');
</script>

<i title="{x}">{x} {await q('t')}</i>{#if true}<u>{x}</u>{/if}<Leaf {q} />
