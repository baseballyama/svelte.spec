<script>
	const o = { a: 1 };
</script>

{#if delete o.a}{0o10}{/if}{#key '\0'}{/key}{#snippet f(evals, args)}{evals}{args}{/snippet}{@html [o.interface, (function (a, b) {}).name]}