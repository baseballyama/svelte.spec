<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	const ui = { Card: A, group: { list: { Item: B } }, item: C };
	const Kit = { Card: B };
</script>

<ui.Card /><ui.item /><ui.group.list.Item /><Kit.Card />
