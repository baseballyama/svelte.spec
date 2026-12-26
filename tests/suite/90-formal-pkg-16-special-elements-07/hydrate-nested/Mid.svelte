<script>
	import Leaf from './Leaf.svelte';
	let { v } = $props();
</script>

<meta name="mid" content={v('a')} />{#if v('c')}<Leaf {v} />{/if}
