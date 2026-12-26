<script>
	import C from './C.svelte';
</script>

<C let:x>text</C><C let:x={y}><i>{y}</i></C><C show>plain</C><C show>{#snippet children()}<b>snippet</b>{/snippet}</C>
