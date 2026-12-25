<script module>
	const inner = [1].map(() => typeof b).join();
	export const read = () => [inner, typeof b].join();
</script>

{#snippet b()}<b>s</b>{/snippet}
<i>{read()}</i>
