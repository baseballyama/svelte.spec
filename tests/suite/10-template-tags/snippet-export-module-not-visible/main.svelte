<script module>
	export const x = typeof foo;
</script>

<script>
	let n = $state(1);
</script>

{#snippet foo()}{n}{/snippet}
<p>{x}</p>
