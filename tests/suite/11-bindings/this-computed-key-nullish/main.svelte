<script>
	let value = $state('hello');
	let elements = {};
</script>

{#if value}
	<span bind:this={elements[value.toUpperCase()]}>{value}</span>
{/if}
<button onclick={() => (value = undefined)}>clear</button>
<button onclick={() => console.log(Object.keys(elements).join(','), elements.HELLO === null ? null : elements.HELLO?.tagName)}>log</button>
