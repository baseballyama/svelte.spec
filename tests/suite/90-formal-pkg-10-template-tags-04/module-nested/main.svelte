<script module>
	const inner = typeof b;
	export const read = () => [inner, typeof b].join();
</script>

{#if true}{#snippet b()}<b>s</b>{/snippet}{@render b()}{/if}
<i>{read()}</i>
