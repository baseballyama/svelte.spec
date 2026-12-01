<script>
	let n = $state(1);
	export { plain, counter };
</script>

{#snippet plain()}<b>x</b>{/snippet}
{#snippet counter()}<i>{n}</i>{/snippet}
