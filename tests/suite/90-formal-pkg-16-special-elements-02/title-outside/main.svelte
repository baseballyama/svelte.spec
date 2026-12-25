<script>
	import Child from './Child.svelte';
	let h = () => {};
	let onkeydown = h, onerror = h, failed = null, pending = null, title = 'a';
	let tag = 'div', c = true, list = [1], promise = null, o = {};
</script>

<svg><title class="a" {...o} use:h {@attach h}><!-- a -->{@html tag}</title></svg>
{#if c}<title id="a">{#if c}a{/if}</title>{/if}
