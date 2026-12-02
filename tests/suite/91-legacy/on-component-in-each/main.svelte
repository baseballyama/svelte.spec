<script>
	import Widget from './Widget.svelte';
	let items = ['a', 'b', 'c'];
	let clicks = [];
</script>

{#each items as item}
	<Widget on:foo={() => (clicks = [...clicks, item])} />
{/each}
<p>{clicks.join(',')}</p>
