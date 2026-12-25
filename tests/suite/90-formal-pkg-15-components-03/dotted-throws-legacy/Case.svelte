<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	const ui = { Card: A, group: { list: { Item: B } }, item: C };
</script>

<ui.missing.Item />
