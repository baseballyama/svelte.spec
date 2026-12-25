<script>
	let s = $state(0);
	let a = /* svelte-ignore state_referenced_locally */ (s);
	let b = /* svelte-ignore state_referenced_locally */ ((/* c */ s)) + s;
	let c = Math.max(/* svelte-ignore state_referenced_locally */ (s, s), s);
	let d = [/* svelte-ignore state_referenced_locally, foo */ (s)];
</script>
{a}{b}{c}{d}{/* svelte-ignore bar */ (a)}{#if /* svelte-ignore baz */ ((a))}x{/if}
