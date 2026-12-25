<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#snippet failed(error)}{error.name}{/snippet}

<output><svelte:boundary {failed}>{#each [{ a: 1, c: 2 }] as { a, b = c, c }}<p>{a}|{b}|{c}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [{ a: 1, b: 3, c: 2 }] as { a, b = J(c), c }}<p>{a}|{b}|{c}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [{ a: 1 }] as { a = a }}<p>{a}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [[undefined, 1]] as [a = b, b]}<p>{a}|{b}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [[null, 1]] as [a = J(b), b]}<p>{J(a)}|{b}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [{ b: 2 }] as { a = true ? 1 : b, b }}<p>{a}|{b}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [{ b: 2 }] as { a = n || b, b }}<p>{a}|{b}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [{ p: {}, b: 2 }] as { p: { a = b }, b }}<p>{a}|{b}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [{ b: 2 }] as { a = r, ...r }}<p>{J(r)}|{J(a)}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [{}] as { a = b, b = 1 }}<p>{a}|{b}</p>{/each}</svelte:boundary></output>
<output><svelte:boundary {failed}>{#each [{ a: 1 }] as { a, b = a }}<p>{a}|{b}</p>{/each}</svelte:boundary></output>
