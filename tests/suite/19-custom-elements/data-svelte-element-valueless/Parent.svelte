<svelte:options customElement="ce-t-valueless-parent" />

<script>
	import './Widget.svelte';

	export let items = ['a', 'b', 'c'];
	export let flagged = false;
</script>

<ce-t-valueless-widget {items} flag1={flagged} flag2></ce-t-valueless-widget>
